module

public import ProcessGuard.Model

public section

/-! A bounded registry of exact, pidfd-backed process-group identities. -/

namespace ProcessGuard

inductive RegistryError where
  | full
  | notFound
  | duplicate
deriving BEq, DecidableEq, Repr

namespace RegistryError

def render : RegistryError → String
  | .full => "process-group registry is full"
  | .notFound => "process-group registration was not found"
  | .duplicate => "process group or registration token is already registered"

instance : ToString RegistryError where
  toString := render

end RegistryError

/--
The retained entry list carries both uniqueness properties required for safe
pidfd custody: an opaque token names at most one entry, and a numeric PGID can
have at most one pinned identity.  The latter prevents duplicate tentative
registrations from creating independent authority over one group.
-/
structure GroupRegistry where
  private mk ::
  values : List BoundProcessGroup
  tokensUnique : values.Pairwise (fun left right => left.token ≠ right.token)
  groupsUnique : values.Pairwise
    (fun left right => left.processGroup ≠ right.processGroup)
  withinCapacity : values.length ≤ maxRegisteredGroups

namespace GroupRegistry

def empty : GroupRegistry := .mk [] .nil .nil (Nat.zero_le _)

@[simp] theorem empty_values : empty.values = [] := by
  simp [empty]

instance : EmptyCollection GroupRegistry := ⟨empty⟩

instance : BEq GroupRegistry where
  beq left right := left.values == right.values

instance : Repr GroupRegistry where
  reprPrec registry _ := repr registry.values

def size (registry : GroupRegistry) : Nat := registry.values.length

def isEmpty (registry : GroupRegistry) : Bool := registry.values.isEmpty

def findToken? (registry : GroupRegistry) (token : RegistrationToken) :
    Option BoundProcessGroup :=
  registry.values.find? fun entry => entry.token == token

theorem findToken?_eq_find (registry : GroupRegistry) (token : RegistrationToken) :
    registry.findToken? token = registry.values.find? (fun entry => entry.token == token) := by rfl

def findGroup? (registry : GroupRegistry) (processGroup : ProcessGroupId) :
    Option BoundProcessGroup :=
  registry.values.find? fun entry => entry.processGroup == processGroup

def containsToken (registry : GroupRegistry) (token : RegistrationToken) : Bool :=
  (registry.findToken? token).isSome

def containsGroup
    (registry : GroupRegistry) (processGroup : ProcessGroupId) : Bool :=
  (registry.findGroup? processGroup).isSome

def toArray (registry : GroupRegistry) : Array BoundProcessGroup :=
  registry.values.toArray

def confirmed (registry : GroupRegistry) : Array BoundProcessGroup :=
  (registry.values.filter fun entry => entry.phase == .confirmed).toArray

/-- The proposition used by supervisor ownership state to exclude its groups. -/
@[expose] def ExcludesPgid (registry : GroupRegistry) (pgid : UInt32) : Prop :=
  ∀ entry, entry ∈ registry.values → entry.processGroup.value ≠ pgid

theorem token_pairwise (registry : GroupRegistry) :
    registry.values.Pairwise (fun left right => left.token ≠ right.token) :=
  registry.tokensUnique

theorem group_pairwise (registry : GroupRegistry) :
    registry.values.Pairwise
      (fun left right => left.processGroup ≠ right.processGroup) :=
  registry.groupsUnique

theorem size_le_capacity (registry : GroupRegistry) :
    registry.size ≤ maxRegisteredGroups :=
  registry.withinCapacity

private def HasToken
    (registry : GroupRegistry) (token : RegistrationToken) : Bool :=
  registry.values.any fun entry => entry.token == token

private def HasGroup
    (registry : GroupRegistry) (processGroup : ProcessGroupId) : Bool :=
  registry.values.any fun entry => entry.processGroup == processGroup

/-- Add one freshly opened tentative pidfd identity. -/
def add (registry : GroupRegistry) (entry : BoundProcessGroup) :
    Except RegistryError GroupRegistry :=
  if tokenPresent : registry.HasToken entry.token then
    .error .duplicate
  else if groupPresent : registry.HasGroup entry.processGroup then
    .error .duplicate
  else if full : maxRegisteredGroups ≤ registry.size then
    .error .full
  else
    .ok (.mk
      (registry.values ++ [entry])
      (List.pairwise_append.mpr ⟨
        registry.tokensUnique,
        List.pairwise_singleton _ _,
        by
          intro previous previousMember added addedMember
          have addedIsEntry : added = entry := List.mem_singleton.mp addedMember
          cases addedIsEntry
          intro equal
          apply tokenPresent
          rw [HasToken, List.any_eq_true]
          exact ⟨previous, previousMember, by simp [equal]⟩⟩)
      (List.pairwise_append.mpr ⟨
        registry.groupsUnique,
        List.pairwise_singleton _ _,
        by
          intro previous previousMember added addedMember
          have addedIsEntry : added = entry := List.mem_singleton.mp addedMember
          cases addedIsEntry
          intro equal
          apply groupPresent
          rw [HasGroup, List.any_eq_true]
          exact ⟨previous, previousMember, by simp [equal]⟩⟩)
      (by
        simpa only [size, List.length_append, List.length_singleton, Nat.succ_eq_add_one]
          using Nat.succ_le_of_lt (Nat.lt_of_not_ge full)))

private def confirmEntry
    (token : RegistrationToken) (entry : BoundProcessGroup) : BoundProcessGroup :=
  if entry.token == token then { entry with phase := .confirmed } else entry

@[simp] private theorem confirmEntry_token
    (token : RegistrationToken) (entry : BoundProcessGroup) :
    (confirmEntry token entry).token = entry.token := by
  unfold confirmEntry
  split <;> rfl

@[simp] private theorem confirmEntry_group
    (token : RegistrationToken) (entry : BoundProcessGroup) :
    (confirmEntry token entry).processGroup = entry.processGroup := by
  unfold confirmEntry
  split <;> rfl

/-- Confirm a tentative identity without changing either uniqueness key. -/
def confirm (registry : GroupRegistry) (token : RegistrationToken) :
    Except RegistryError GroupRegistry :=
  if present : registry.HasToken token then
    let values := registry.values.map (confirmEntry token)
    .ok (.mk values
      (List.pairwise_map.mpr (registry.tokensUnique.imp (by
        intro left right different
        simpa using different)))
      (List.pairwise_map.mpr (registry.groupsUnique.imp (by
        intro left right different
        simpa using different)))
      (by simpa [values] using registry.withinCapacity))
  else
    .error .notFound

/-- CONFIRM changes only the selected entry's phase, never its pinned descriptor. -/
theorem confirm_exact_entry (registry next : GroupRegistry) (token : RegistrationToken)
    (entry : BoundProcessGroup) (lookup : registry.findToken? token = some entry)
    (success : registry.confirm token = .ok next) :
    next.findToken? token = some { entry with phase := .confirmed } := by
  have tokenMatches : (entry.token == token) = true :=
    List.find?_some (p := fun candidate : BoundProcessGroup => candidate.token == token) lookup
  unfold confirm at success
  split at success
  · cases success
    simp only [findToken?, List.find?_map, Function.comp_def, confirmEntry_token]
    change Option.map (confirmEntry token) (registry.findToken? token) = _
    rw [lookup]
    simp [confirmEntry, tokenMatches]
  · contradiction

/-- Remove one token and return the exact pidfd entry whose custody ended. -/
def remove (registry : GroupRegistry) (token : RegistrationToken) :
    Except RegistryError (BoundProcessGroup × GroupRegistry) :=
  match registry.findToken? token with
  | none => .error .notFound
  | some entry =>
      let keep := fun candidate : BoundProcessGroup => candidate.token != token
      let values := registry.values.filter keep
      .ok (entry, .mk values
        (registry.tokensUnique.filter keep)
        (registry.groupsUnique.filter keep)
        (Nat.le_trans (List.length_filter_le keep registry.values)
          registry.withinCapacity))

/-- Removal returns the same retained identity selected by token lookup. -/
theorem remove_returns_lookup
    (registry next : GroupRegistry) (token : RegistrationToken)
    (removed : BoundProcessGroup)
    (success : registry.remove token = .ok (removed, next)) :
    registry.findToken? token = some removed := by
  unfold remove at success
  split at success
  · contradiction
  · cases success; assumption

/-- A retired token no longer resolves to any group or descriptor. -/
theorem remove_token_absent
    (registry next : GroupRegistry) (token : RegistrationToken)
    (removed : BoundProcessGroup)
    (success : registry.remove token = .ok (removed, next)) :
    next.findToken? token = none := by
  unfold remove at success
  split at success
  · contradiction
  · cases success
    simp only [findToken?, List.find?_eq_none]
    intro entry member
    have different := (List.mem_filter.mp member).2
    simpa using different

/-- Successful insertion appends exactly the new identity. -/
theorem add_values (registry next : GroupRegistry) (entry : BoundProcessGroup)
    (success : registry.add entry = .ok next) :
    next.values = registry.values ++ [entry] := by
  unfold add at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  split at success <;> try contradiction
  cases success
  rfl

/-- Confirmation preserves every property of retained registration tokens. -/
theorem confirm_preserves_token_property
    (registry next : GroupRegistry) (token : RegistrationToken)
    (property : RegistrationToken → Prop)
    (holds : ∀ entry, entry ∈ registry.values → property entry.token)
    (success : registry.confirm token = .ok next) :
    ∀ entry, entry ∈ next.values → property entry.token := by
  intro entry member
  unfold confirm at success
  split at success <;> try contradiction
  cases success
  simp only [List.mem_map] at member
  obtain ⟨previous, previousMember, equal⟩ := member
  subst entry
  simpa using holds previous previousMember

/-- Removal retains only entries already present in the registry. -/
theorem remove_mem
    (registry next : GroupRegistry) (token : RegistrationToken)
    (removedEntry entry : BoundProcessGroup)
    (success : registry.remove token = .ok (removedEntry, next))
    (member : entry ∈ next.values) : entry ∈ registry.values := by
  unfold remove at success
  split at success <;> try contradiction
  cases success
  exact (List.mem_filter.mp member).1

/-- Adding an allowed group preserves exclusion of a protected process group. -/
theorem add_preserves_exclusion
    (registry next : GroupRegistry)
    (entry : BoundProcessGroup)
    (pgid : UInt32)
    (registryExcludes : registry.ExcludesPgid pgid)
    (groupAllowed : entry.processGroup.value ≠ pgid)
    (added : registry.add entry = .ok next) :
    next.ExcludesPgid pgid := by
  intro member memberInNext
  unfold add at added
  split at added <;> try contradiction
  split at added <;> try contradiction
  split at added <;> try contradiction
  cases added
  have cases := List.mem_append.mp memberInNext
  cases cases with
  | inl wasPresent => exact registryExcludes member wasPresent
  | inr isAdded =>
      have memberIsEntry : member = entry := List.mem_singleton.mp isAdded
      cases memberIsEntry
      exact groupAllowed

/-- Confirming cannot introduce a protected process group. -/
theorem confirm_preserves_exclusion
    (registry next : GroupRegistry)
    (token : RegistrationToken)
    (pgid : UInt32)
    (registryExcludes : registry.ExcludesPgid pgid)
    (confirmed : registry.confirm token = .ok next) :
    next.ExcludesPgid pgid := by
  intro member memberInNext
  unfold confirm at confirmed
  split at confirmed <;> try contradiction
  cases confirmed
  simp only [List.mem_map] at memberInNext
  rcases memberInNext with ⟨previous, previousMember, equal⟩
  subst member
  simpa using registryExcludes previous previousMember

/-- Removing a token cannot introduce a protected process group. -/
theorem remove_preserves_exclusion
    (registry next : GroupRegistry)
    (token : RegistrationToken)
    (entry : BoundProcessGroup)
    (pgid : UInt32)
    (registryExcludes : registry.ExcludesPgid pgid)
    (removed : registry.remove token = .ok (entry, next)) :
    next.ExcludesPgid pgid := by
  intro member memberInNext
  unfold remove at removed
  split at removed <;> try contradiction
  cases removed
  exact registryExcludes member (List.mem_filter.mp memberInNext).1

end GroupRegistry

end ProcessGuard
