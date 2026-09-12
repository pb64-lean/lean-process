module

public import ProcessGuard.Registry

public section

/-!
Proof-bearing state used by the production supervisor.

`OwnedGroups` prevents the guard and daemon process groups from entering the
managed-group registry. `HeartbeatWindow` makes the startup/renewed phase and
the origin of every deadline explicit, rather than exposing a freely mutable
deadline field.
-/

namespace ProcessGuard

inductive OwnershipError where
  | forbidden
  | registry (error : RegistryError)
deriving BEq, DecidableEq, Repr

/--
The process groups owned by a generation, together with proofs that neither
protected group can occur in its independently managed registry.
-/
structure OwnedGroups where
  private mk ::
  guardPgid : UInt32
  daemonPgid : UInt32
  registry : GroupRegistry
  guardExcluded : registry.ExcludesPgid guardPgid
  daemonExcluded : registry.ExcludesPgid daemonPgid

namespace OwnedGroups

/-- Start a generation with an empty certified registry. -/
def empty (guardPgid daemonPgid : UInt32) : OwnedGroups :=
  .mk guardPgid daemonPgid .empty
    (by
      intro group member
      simp at member)
    (by
      intro group member
      simp at member)

def containsToken (groups : OwnedGroups) (token : RegistrationToken) : Bool :=
  groups.registry.containsToken token

def containsGroup (groups : OwnedGroups) (group : ProcessGroupId) : Bool :=
  groups.registry.containsGroup group

def findToken? (groups : OwnedGroups) (token : RegistrationToken) :
    Option BoundProcessGroup :=
  groups.registry.findToken? token

def toArray (groups : OwnedGroups) : Array BoundProcessGroup :=
  groups.registry.toArray

def confirmed (groups : OwnedGroups) : Array BoundProcessGroup :=
  groups.registry.confirmed

def size (groups : OwnedGroups) : Nat := groups.registry.size

def isForbidden (groups : OwnedGroups) (group : ProcessGroupId) : Bool :=
  group.value == groups.guardPgid || group.value == groups.daemonPgid

/--
Register a group through the proof-bearing ownership transition. Successful
results are necessarily unique, bounded, and exclude both protected PGIDs.
-/
def register (groups : OwnedGroups) (entry : BoundProcessGroup) :
    Except OwnershipError OwnedGroups :=
  if isGuard : entry.processGroup.value = groups.guardPgid then
    .error .forbidden
  else if isDaemon : entry.processGroup.value = groups.daemonPgid then
    .error .forbidden
  else
    match added : groups.registry.add entry with
    | .error error => .error (.registry error)
    | .ok registry =>
        .ok (.mk
          groups.guardPgid
          groups.daemonPgid
          registry
          (GroupRegistry.add_preserves_exclusion
            groups.registry registry entry groups.guardPgid
            groups.guardExcluded isGuard added)
          (GroupRegistry.add_preserves_exclusion
            groups.registry registry entry groups.daemonPgid
            groups.daemonExcluded isDaemon added))

/-- Confirmation changes signaling authority without changing either key. -/
def confirm (groups : OwnedGroups) (token : RegistrationToken) :
    Except OwnershipError OwnedGroups :=
  match confirmed : groups.registry.confirm token with
  | .error error => .error (.registry error)
  | .ok registry =>
      .ok (.mk
        groups.guardPgid
        groups.daemonPgid
        registry
        (GroupRegistry.confirm_preserves_exclusion
          groups.registry registry token groups.guardPgid
          groups.guardExcluded confirmed)
        (GroupRegistry.confirm_preserves_exclusion
          groups.registry registry token groups.daemonPgid
          groups.daemonExcluded confirmed))

/-- Remove a token while returning the exact pidfd whose custody ended. -/
def remove (groups : OwnedGroups) (token : RegistrationToken) :
    Except OwnershipError (BoundProcessGroup × OwnedGroups) :=
  match removed : groups.registry.remove token with
    | .error error => .error (.registry error)
    | .ok (entry, registry) =>
        .ok (entry, .mk
          groups.guardPgid
          groups.daemonPgid
          registry
          (GroupRegistry.remove_preserves_exclusion
            groups.registry registry token entry groups.guardPgid
            groups.guardExcluded removed)
          (GroupRegistry.remove_preserves_exclusion
            groups.registry registry token entry groups.daemonPgid
            groups.daemonExcluded removed))

/-- The complete registry/ownership invariant consumed by the supervisor. -/
def Invariant (groups : OwnedGroups) : Prop :=
  groups.registry.values.Pairwise
      (fun left right => left.token ≠ right.token) ∧
  groups.registry.values.Pairwise
      (fun left right => left.processGroup ≠ right.processGroup) ∧
  groups.registry.size ≤ maxRegisteredGroups ∧
  groups.registry.ExcludesPgid groups.guardPgid ∧
  groups.registry.ExcludesPgid groups.daemonPgid

theorem invariant (groups : OwnedGroups) : groups.Invariant :=
  ⟨groups.registry.token_pairwise,
    groups.registry.group_pairwise,
    groups.registry.size_le_capacity,
    groups.guardExcluded,
    groups.daemonExcluded⟩

/-- A successful registration is a general invariant-preserving transition. -/
theorem register_preserves_invariant
    (groups next : OwnedGroups)
    (entry : BoundProcessGroup)
    (_ : groups.register entry = .ok next) :
    next.Invariant :=
  next.invariant

/-- Confirmation and removal are general invariant-preserving transitions. -/
theorem confirm_preserves_invariant
    (groups next : OwnedGroups) (token : RegistrationToken)
    (_ : groups.confirm token = .ok next) : next.Invariant := next.invariant

theorem remove_preserves_invariant
    (groups next : OwnedGroups) (token : RegistrationToken)
    (entry : BoundProcessGroup)
    (_ : groups.remove token = .ok (entry, next)) : next.Invariant := next.invariant

/-- Successful registration appends exactly the newly bound identity. -/
theorem register_values
    (groups next : OwnedGroups) (entry : BoundProcessGroup)
    (success : groups.register entry = .ok next) :
    next.registry.values = groups.registry.values ++ [entry] := by
  simp only [register] at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  split at success <;> try contradiction
  rename_i registry added
  cases success
  exact GroupRegistry.add_values _ _ _ added

/-- Confirmation preserves every proposition which depends only on a token. -/
theorem confirm_preserves_token_property
    (groups next : OwnedGroups) (token : RegistrationToken)
    (property : RegistrationToken → Prop)
    (holds : ∀ entry, entry ∈ groups.registry.values → property entry.token)
    (success : groups.confirm token = .ok next) :
    ∀ entry, entry ∈ next.registry.values → property entry.token := by
  intro entry member
  simp only [confirm] at success
  split at success <;> try contradiction
  rename_i registry confirmed
  cases success
  exact GroupRegistry.confirm_preserves_token_property
    _ _ _ property holds confirmed entry member

/-- Removal preserves every proposition which holds of all retained tokens. -/
theorem remove_preserves_token_property
    (groups next : OwnedGroups) (token : RegistrationToken)
    (removedEntry : BoundProcessGroup)
    (property : RegistrationToken → Prop)
    (holds : ∀ entry, entry ∈ groups.registry.values → property entry.token)
    (success : groups.remove token = .ok (removedEntry, next)) :
    ∀ entry, entry ∈ next.registry.values → property entry.token := by
  intro entry member
  simp only [remove] at success
  split at success <;> try contradiction
  rename_i exactEntry registry removed
  cases success
  exact holds entry (GroupRegistry.remove_mem _ _ _ _ _ removed member)

theorem register_preserves_daemon_pgid
    (groups next : OwnedGroups) (entry : BoundProcessGroup)
    (success : groups.register entry = .ok next) :
    next.daemonPgid = groups.daemonPgid := by
  unfold register at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  split at success <;> try contradiction
  cases success
  rfl

theorem confirm_preserves_daemon_pgid
    (groups next : OwnedGroups) (token : RegistrationToken)
    (success : groups.confirm token = .ok next) :
    next.daemonPgid = groups.daemonPgid := by
  unfold confirm at success
  split at success <;> try contradiction
  cases success
  rfl

theorem remove_preserves_daemon_pgid
    (groups next : OwnedGroups) (token : RegistrationToken)
    (entry : BoundProcessGroup)
    (success : groups.remove token = .ok (entry, next)) :
    next.daemonPgid = groups.daemonPgid := by
  unfold remove at success
  split at success <;> try contradiction
  cases success
  rfl

end OwnedGroups

private theorem registrationToken_toNat_of_created
    (value : Nat) (token : RegistrationToken)
    (created : RegistrationToken.ofNat? value = some token) :
    token.toNat = value := by
  exact RegistrationToken.toNat_of_created value token created

private theorem registrationToken_value_le_intMax
    (value : Nat) (token : RegistrationToken)
    (created : RegistrationToken.ofNat? value = some token) :
    value ≤ intMax := by
  exact (RegistrationToken.bounds_of_created value token created).2

inductive RegistrationInventoryError where
  | tokenExhausted
  | ownership (error : OwnershipError)
deriving BEq, DecidableEq, Repr

/--
All registered pidfd identities for one daemon generation.

The type index makes the protected daemon process group definitionally belong
to the same direct child retained by `SupervisorState`.  The private frontier
is monotone under every exported transition.  Every retained opaque token is
strictly below it, so the token selected for the next successful registration
cannot alias any live custody and removal can never make a token reusable.
-/
structure RegistrationInventory (daemonPid : UInt32) where
  private mk ::
  ownedGroups : OwnedGroups
  nextRegistrationToken : Nat
  daemonGroupIsLeader : ownedGroups.daemonPgid = daemonPid
  frontierPositive : 1 ≤ nextRegistrationToken
  frontierBounded : nextRegistrationToken ≤ intMax + 1
  retainedBelowFrontier :
    ∀ entry, entry ∈ ownedGroups.registry.values →
      entry.token.toNat < nextRegistrationToken

namespace RegistrationInventory

def empty (guardPgid daemonPid : UInt32) : RegistrationInventory daemonPid :=
  .mk (.empty guardPgid daemonPid) 1 rfl (by omega) (by simp [intMax])
    (by
      intro entry member
      simp [OwnedGroups.empty] at member)

def containsToken
    (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) : Bool :=
  inventory.ownedGroups.containsToken token

def containsGroup
    (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) : Bool :=
  inventory.ownedGroups.containsGroup group

def findToken?
    (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) : Option BoundProcessGroup :=
  inventory.ownedGroups.findToken? token

def toArray (inventory : RegistrationInventory daemonPid) :
    Array BoundProcessGroup :=
  inventory.ownedGroups.toArray

def confirmed (inventory : RegistrationInventory daemonPid) :
    Array BoundProcessGroup :=
  inventory.ownedGroups.confirmed

def size (inventory : RegistrationInventory daemonPid) : Nat :=
  inventory.ownedGroups.size

def daemonPgid (inventory : RegistrationInventory daemonPid) : UInt32 :=
  inventory.ownedGroups.daemonPgid

def isForbidden
    (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) : Bool :=
  inventory.ownedGroups.isForbidden group

def nextToken? (inventory : RegistrationInventory daemonPid) :
    Option RegistrationToken :=
  RegistrationToken.ofNat? inventory.nextRegistrationToken

/-- Allocate exactly the frontier token and retain the newly opened pidfd. -/
def register
    (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32) :
    Except RegistrationInventoryError
      (RegistrationToken × RegistrationInventory daemonPid) :=
  match created : inventory.nextToken? with
  | none => .error .tokenExhausted
  | some token =>
      let entry : BoundProcessGroup := {
        token
        processGroup := group
        leaderHandle
        phase := .tentative
      }
      match added : inventory.ownedGroups.register entry with
      | .error error => .error (.ownership error)
      | .ok ownedGroups =>
          .ok (token, .mk ownedGroups
            (inventory.nextRegistrationToken + 1)
            (by
              rw [OwnedGroups.register_preserves_daemon_pgid
                inventory.ownedGroups ownedGroups entry added]
              exact inventory.daemonGroupIsLeader)
            (by omega)
            (by
              have bounded := registrationToken_value_le_intMax
                inventory.nextRegistrationToken token created
              omega)
            (by
              intro retained member
              rw [OwnedGroups.register_values
                inventory.ownedGroups ownedGroups entry added] at member
              rcases List.mem_append.mp member with previous | newest
              · exact Nat.lt_succ_of_lt
                  (inventory.retainedBelowFrontier retained previous)
              · have equal : retained = entry := List.mem_singleton.mp newest
                cases equal
                change token.toNat < inventory.nextRegistrationToken + 1
                rw [registrationToken_toNat_of_created
                  inventory.nextRegistrationToken token created]
                omega))

/-- Confirmation changes only authority phase; token history is unchanged. -/
def confirm
    (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) :
    Except OwnershipError (RegistrationInventory daemonPid) :=
  match changed : inventory.ownedGroups.confirm token with
  | .error error => .error error
  | .ok ownedGroups =>
      .ok (.mk ownedGroups inventory.nextRegistrationToken
        (by
          rw [OwnedGroups.confirm_preserves_daemon_pgid
            inventory.ownedGroups ownedGroups token changed]
          exact inventory.daemonGroupIsLeader)
        inventory.frontierPositive
        inventory.frontierBounded
        (OwnedGroups.confirm_preserves_token_property
          inventory.ownedGroups ownedGroups token
          (fun retained => retained.toNat < inventory.nextRegistrationToken)
          inventory.retainedBelowFrontier changed))

/-- Removal discharges one pidfd but never rewinds the allocation frontier. -/
def remove
    (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) :
    Except OwnershipError
      (BoundProcessGroup × RegistrationInventory daemonPid) :=
  match changed : inventory.ownedGroups.remove token with
  | .error error => .error error
  | .ok (entry, ownedGroups) =>
      .ok (entry, .mk ownedGroups inventory.nextRegistrationToken
        (by
          rw [OwnedGroups.remove_preserves_daemon_pgid
            inventory.ownedGroups ownedGroups token entry changed]
          exact inventory.daemonGroupIsLeader)
        inventory.frontierPositive
        inventory.frontierBounded
        (OwnedGroups.remove_preserves_token_property
          inventory.ownedGroups ownedGroups token entry
          (fun retained => retained.toNat < inventory.nextRegistrationToken)
          inventory.retainedBelowFrontier changed))

/-- Retirement returns exactly the entry selected before the native absence probe. -/
theorem remove_returns_lookup
    (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (removed : BoundProcessGroup)
    (success : inventory.remove token = .ok (removed, remaining)) :
    inventory.findToken? token = some removed := by
  unfold remove at success
  split at success
  · contradiction
  · rename_i entry groups ownership
    cases success
    unfold OwnedGroups.remove at ownership
    split at ownership
    · contradiction
    · rename_i entry registry removal
      cases ownership
      exact GroupRegistry.remove_returns_lookup _ _ _ _ removal

/-- Retirement clears the authority lookup without rewinding the token frontier. -/
theorem remove_token_absent
    (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (removed : BoundProcessGroup)
    (success : inventory.remove token = .ok (removed, remaining)) :
    remaining.findToken? token = none := by
  unfold remove at success
  split at success
  · contradiction
  · rename_i entry groups ownership
    cases success
    unfold OwnedGroups.remove at ownership
    split at ownership
    · contradiction
    · rename_i entry registry removal
      cases ownership
      exact GroupRegistry.remove_token_absent _ _ _ _ removal

theorem daemon_identity (inventory : RegistrationInventory daemonPid) :
    inventory.daemonPgid = daemonPid :=
  inventory.daemonGroupIsLeader

theorem retained_token_below_frontier
    (inventory : RegistrationInventory daemonPid)
    (entry : BoundProcessGroup)
    (member : entry ∈ inventory.ownedGroups.registry.values) :
    entry.token.toNat < inventory.nextRegistrationToken :=
  inventory.retainedBelowFrontier entry member

theorem frontier_token_is_not_retained
    (inventory : RegistrationInventory daemonPid)
    (entry : BoundProcessGroup)
    (member : entry ∈ inventory.ownedGroups.registry.values)
    (token : RegistrationToken)
    (created : inventory.nextToken? = some token) :
    entry.token ≠ token := by
  intro equal
  have below := inventory.retained_token_below_frontier entry member
  rw [equal, registrationToken_toNat_of_created
    inventory.nextRegistrationToken token created] at below
  omega

theorem register_increments_frontier
    (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32)
    (token : RegistrationToken)
    (success : inventory.register group leaderHandle = .ok (token, next)) :
    next.nextRegistrationToken = inventory.nextRegistrationToken + 1 := by
  unfold register at success
  split at success <;> try contradiction
  dsimp only at success
  split at success <;> try contradiction
  cases success
  rfl

theorem register_uses_frontier
    (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32)
    (token : RegistrationToken)
    (success : inventory.register group leaderHandle = .ok (token, next)) :
    token.toNat = inventory.nextRegistrationToken := by
  unfold register at success
  split at success <;> try contradiction
  rename_i allocated created
  dsimp only at success
  split at success <;> try contradiction
  cases success
  exact registrationToken_toNat_of_created
    inventory.nextRegistrationToken token created

/-- Acknowledged REGISTER retains exactly the acquired descriptor in tentative custody. -/
theorem register_exact_entry (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32) (token : RegistrationToken)
    (success : inventory.register group leaderHandle = .ok (token, next)) :
    next.findToken? token = some ⟨token, group, leaderHandle, .tentative⟩ := by
  unfold register at success
  split at success
  · contradiction
  · rename_i actual created
    dsimp only at success
    split at success
    · contradiction
    · rename_i groups registered
      cases success
      have added := OwnedGroups.register_values _ _ _ registered
      simp only [findToken?, OwnedGroups.findToken?, GroupRegistry.findToken?_eq_find]
      rw [added, List.find?_append]
      have absent : inventory.ownedGroups.registry.values.find?
          (fun entry => entry.token == token) = none := by
        apply List.find?_eq_none.mpr
        intro entry member
        simp [inventory.frontier_token_is_not_retained entry member token created]
      simp [absent]

/-- CONFIRM retains the original token, PGID, and pidfd while enabling signaling. -/
theorem confirm_exact_entry (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup)
    (lookup : inventory.findToken? token = some entry)
    (success : inventory.confirm token = .ok next) :
    next.findToken? token = some { entry with phase := .confirmed } := by
  unfold confirm at success
  split at success
  · contradiction
  · rename_i groups changed
    cases success
    unfold OwnedGroups.confirm at changed
    split at changed
    · contradiction
    · rename_i registry confirmed
      cases changed
      exact GroupRegistry.confirm_exact_entry _ _ _ _ lookup confirmed

theorem confirm_preserves_frontier
    (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken)
    (success : inventory.confirm token = .ok next) :
    next.nextRegistrationToken = inventory.nextRegistrationToken := by
  unfold confirm at success
  split at success <;> try contradiction
  cases success
  rfl

theorem remove_preserves_frontier
    (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup)
    (success : inventory.remove token = .ok (entry, next)) :
    next.nextRegistrationToken = inventory.nextRegistrationToken := by
  unfold remove at success
  split at success <;> try contradiction
  cases success
  rfl

theorem register_fails_when_frontier_exhausted
    (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32)
    (exhausted : intMax < inventory.nextRegistrationToken) :
    inventory.register group leaderHandle = .error .tokenExhausted := by
  have noToken :
      RegistrationToken.ofNat? inventory.nextRegistrationToken = none := by
    apply (RegistrationToken.ofNat?_eq_none_iff _).mpr
    omega
  unfold register nextToken?
  split
  · rfl
  · rename_i token created
    rw [noToken] at created
    contradiction

theorem maximum_registration_exhausts_frontier
    (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (leaderHandle : UInt32)
    (token : RegistrationToken)
    (atMaximum : inventory.nextRegistrationToken = intMax)
    (success : inventory.register group leaderHandle = .ok (token, next)) :
    next.nextRegistrationToken = intMax + 1 ∧ next.nextToken? = none := by
  have incremented := inventory.register_increments_frontier
    next group leaderHandle token success
  have frontier : next.nextRegistrationToken = intMax + 1 := by omega
  constructor
  · exact frontier
  · unfold nextToken?
    apply (RegistrationToken.ofNat?_eq_none_iff _).mpr
    rw [frontier]
    omega

end RegistrationInventory

/-- The lifecycle of heartbeat supervision for a generation. -/
inductive HeartbeatPhase where
  | unstarted
  | startup
  | renewed
deriving BEq, DecidableEq, Repr

/-- The only legal heartbeat phase changes for one supervisor generation. -/
inductive HeartbeatPhase.LegalTransition : HeartbeatPhase → HeartbeatPhase → Prop where
  | beginStartup : LegalTransition .unstarted .startup
  | acceptFirstPing : LegalTransition .startup .renewed
  | acceptPing : LegalTransition .renewed .renewed

/-- A rejected heartbeat state transition. -/
inductive HeartbeatError where
  | illegalTransition (source destination : HeartbeatPhase)
  | deadlineOverflow
deriving BEq, DecidableEq, Repr

/--
A heartbeat deadline represented by the observation that established it and
the applicable timeout. Its deadline is derived, never independently mutated.

The steady-state timeout is retained as configuration, and the proof field
ensures that every renewed window uses exactly that configured timeout. The
deadline-fit proof rules out modular `UInt64` wraparound for every live window.
-/
structure HeartbeatWindow where
  private mk ::
  phase : HeartbeatPhase
  observedAtMs : UInt64
  timeoutMs : UInt64
  steadyTimeoutMs : UInt64
  deadlineFits : observedAtMs.toNat + timeoutMs.toNat < 2 ^ 64
  renewedUsesSteadyTimeout : phase = .renewed → timeoutMs = steadyTimeoutMs

namespace HeartbeatWindow

def configured (steadyTimeoutMs : UInt64) : HeartbeatWindow :=
  .mk .unstarted 0 0 steadyTimeoutMs
    (by exact UInt64.toNat_lt (0 : UInt64))
    (by intro impossible; cases impossible)

/--
Establish the first-heartbeat deadline exactly once, without changing steady
configuration. A deadline which would wrap `UInt64` is rejected.
-/
def beginStartup
    (previous : HeartbeatWindow) (startedAtMs startupTimeoutMs : UInt64) :
    Except HeartbeatError HeartbeatWindow :=
  if phaseIsLegal : previous.phase = .unstarted then
    if deadlineFits : startedAtMs.toNat + startupTimeoutMs.toNat < 2 ^ 64 then
      .ok (.mk .startup startedAtMs startupTimeoutMs previous.steadyTimeoutMs
        deadlineFits (by intro impossible; cases impossible))
    else
      .error .deadlineOverflow
  else
    .error (.illegalTransition previous.phase .startup)

/--
Accept a PING only after startup has begun. The renewed deadline cannot wrap
and always uses the configured steady-state timeout.
-/
def renew (previous : HeartbeatWindow) (observedAtMs : UInt64) :
    Except HeartbeatError HeartbeatWindow :=
  if phaseIsLegal : previous.phase = .startup ∨ previous.phase = .renewed then
    if deadlineFits :
        observedAtMs.toNat + previous.steadyTimeoutMs.toNat < 2 ^ 64 then
      .ok (.mk .renewed observedAtMs
        previous.steadyTimeoutMs previous.steadyTimeoutMs
        deadlineFits (by intro; rfl))
    else
      .error .deadlineOverflow
  else
    .error (.illegalTransition previous.phase .renewed)

def deadlineMs (heartbeat : HeartbeatWindow) : UInt64 :=
  heartbeat.observedAtMs + heartbeat.timeoutMs

@[simp] theorem configured_phase (steadyTimeoutMs : UInt64) :
    (configured steadyTimeoutMs).phase = .unstarted := by rfl

/-- The machine deadline has the mathematical, non-modular value claimed. -/
@[simp] theorem deadline_toNat (heartbeat : HeartbeatWindow) :
    heartbeat.deadlineMs.toNat =
      heartbeat.observedAtMs.toNat + heartbeat.timeoutMs.toNat := by
  rw [deadlineMs, UInt64.toNat_add,
    Nat.mod_eq_of_lt heartbeat.deadlineFits]

/-- Every successful startup operation is a legal phase transition. -/
theorem beginStartup_is_legal
    (previous next : HeartbeatWindow)
    (startedAtMs startupTimeoutMs : UInt64)
    (success : previous.beginStartup startedAtMs startupTimeoutMs = .ok next) :
    HeartbeatPhase.LegalTransition previous.phase next.phase := by
  simp only [beginStartup] at success
  split at success
  · rename_i phaseIsLegal
    split at success
    · cases success
      rw [phaseIsLegal]
      exact .beginStartup
    · contradiction
  · contradiction

/-- Every successful PING operation is a legal phase transition. -/
theorem renew_is_legal
    (previous next : HeartbeatWindow) (observedAtMs : UInt64)
    (success : previous.renew observedAtMs = .ok next) :
    HeartbeatPhase.LegalTransition previous.phase next.phase := by
  simp only [renew] at success
  split at success
  · split at success
    · cases success
      rename_i phaseIsLegal deadlineFits
      rcases phaseIsLegal with startup | renewed
      · rw [startup]
        exact .acceptFirstPing
      · rw [renewed]
        exact .acceptPing
    · contradiction
  · contradiction

theorem beginStartup_preserves_steady_timeout
    (previous next : HeartbeatWindow)
    (startedAtMs startupTimeoutMs : UInt64)
    (success : previous.beginStartup startedAtMs startupTimeoutMs = .ok next) :
    next.steadyTimeoutMs = previous.steadyTimeoutMs := by
  simp only [beginStartup] at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  cases success
  rfl

theorem renew_preserves_steady_timeout
    (previous next : HeartbeatWindow) (observedAtMs : UInt64)
    (success : previous.renew observedAtMs = .ok next) :
    next.steadyTimeoutMs = previous.steadyTimeoutMs := by
  simp only [renew] at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  cases success
  rfl

/-- The representation-level invariant available for every runtime window. -/
theorem renewed_uses_configured_timeout (heartbeat : HeartbeatWindow) :
    heartbeat.phase = .renewed →
      heartbeat.timeoutMs = heartbeat.steadyTimeoutMs :=
  heartbeat.renewedUsesSteadyTimeout

/-- Renewal depends only on a legal source phase, PING time, and steady timeout. -/
theorem renew_independent_of_previous
    (left right : HeartbeatWindow)
    (leftStarted : left.phase = .startup ∨ left.phase = .renewed)
    (rightStarted : right.phase = .startup ∨ right.phase = .renewed)
    (sameTimeout : left.steadyTimeoutMs = right.steadyTimeoutMs)
    (observedAtMs : UInt64) :
    left.renew observedAtMs = right.renew observedAtMs := by
  simp [renew, leftStarted, rightStarted, sameTimeout]

end HeartbeatWindow

end ProcessGuard
