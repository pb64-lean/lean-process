module

public import Process.RegistrySource
import all Process.Ownership
import all ProcessGuard.Posix
import all ProcessGuard.GroupEffects
import all ProcessGuard.SupervisorInvariants
import all Process.RegistrySource
import all ProcessGuard.Replies
import all ProcessGuard.CustodyEffects

public section

namespace Process.RegistryRetention

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership

def LiveLease (state : KernelState) (descriptor : Fd) (lease : Nat) : Prop :=
  state.pidfds descriptor = some lease ∧ state.leaseRetired lease = false

def RetainsExcept (closed : List Fd) (before after : KernelState) : Prop :=
  ∀ descriptor lease, descriptor ∉ closed → LiveLease before descriptor lease → LiveLease after descriptor lease

def closedDescriptor : {α : Type} → PidfdEffects.Operation α → List Fd
  | _, .close descriptor => [descriptor]
  | _, _ => []

structure NativeFrames (io : MonadSemantics IO world) (kernel : world → KernelState) : Prop where
  pidfd : ∀ {α} {operation : PidfdEffects.Operation α} {before after result},
    io.execute (PidfdEffects.invoke operation) before result after →
      RetainsExcept (closedDescriptor operation) (kernel before) (kernel after)
  close : ∀ {descriptor before after result},
    io.execute (Posix.Native.closeRaw descriptor) before result after →
      RetainsExcept [descriptor] (kernel before) (kernel after)

def Step (names : KernelNames) {α} (before : KernelState) (operation : PidfdEffects.Operation α)
    (result : α) (after : KernelState) : Prop :=
  PidfdNativeStep names before operation result after ∧ RetainsExcept (closedDescriptor operation) before after

private theorem reject_preserves_other (names : KernelNames) (closed held : Fd) (lease : Nat) (error : Errno)
    (before after : KernelState) (trace : List (Event PidfdEffects.Operation)) (result : SysResult Fd)
    (different : held ≠ closed) (live : LiveLease before held lease)
    (execution : Executes (PidfdEffects.rejectOpened closed error) trace result)
    (observed : Observes (Step names) before trace after) : LiveLease after held lease := by
  cases execution with
  | call finished =>
    cases finished
    cases observed with
    | cons step rest =>
      cases rest
      exact step.2 held lease (by simpa [closedDescriptor]) live

private theorem check_preserves_other (names : KernelNames) (opened held : Fd) (lease : Nat)
    (before after : KernelState) (trace : List (Event PidfdEffects.Operation)) (result : SysResult Fd)
    (different : held ≠ opened) (live : LiveLease before held lease)
    (execution : Executes (PidfdEffects.checkOpened opened) trace result)
    (observed : Observes (Step names) before trace after) : LiveLease after held lease := by
  unfold PidfdEffects.checkOpened at execution
  split at execution
  · exact reject_preserves_other names opened held lease _ before after trace result different live execution observed
  · cases execution with
    | call finished =>
      cases observed with
      | cons step rest =>
        have live := step.2 held lease (by simp [closedDescriptor]) live
        rename_i nativeResult middle
        cases nativeResult with
        | ok ignored => cases finished; cases rest; exact live
        | error error =>
          exact reject_preserves_other names opened held lease error _ _ _ _ different live finished rest

theorem open_preserves_existing_lease (names : KernelNames) (group : Pgid) (held : Fd) (lease : Nat)
    (before after : KernelState) (trace : List (Event PidfdEffects.Operation)) (result : SysResult Fd)
    (live : LiveLease before held lease)
    (execution : Executes (PidfdEffects.openLeader group) trace result)
    (observed : Observes (Step names) before trace after) : LiveLease after held lease := by
  unfold PidfdEffects.openLeader at execution
  split at execution
  · cases execution; cases observed; exact live
  · cases execution with
    | call finished =>
      rename_i tail nativeResult
      cases observed with
      | cons step rest =>
        have kept := step.2 held lease (by simp [closedDescriptor]) live
        cases nativeResult with
        | error error => cases finished; cases rest; exact kept
        | ok opened =>
          obtain ⟨identity, openedLease, current, groupIdentity, fresh, newLease, active, remains, binding, advanced⟩ := step.1
          have different : held ≠ opened := by
            intro same
            rw [← same, live.1] at fresh
            cases fresh
          exact check_preserves_other names opened held lease _ _ _ _ different kept finished rest

theorem probe_preserves_existing_lease (names : KernelNames) (descriptor held : Fd) (lease : Nat)
    (before after : KernelState) (trace : List (Event PidfdEffects.Operation)) (result : SysResult Bool)
    (live : LiveLease before held lease)
    (execution : Executes (PidfdEffects.probe descriptor) trace result)
    (observed : Observes (Step names) before trace after) : LiveLease after held lease := by
  unfold PidfdEffects.probe at execution
  split at execution
  · cases execution; cases observed; exact live
  · cases execution with
    | call finished =>
      cases observed with
      | cons step rest =>
        have kept := step.2 held lease (by simp [closedDescriptor]) live
        dsimp only at finished
        split at finished
        · cases finished; cases rest; exact kept
        · cases finished; cases rest; exact kept
        · cases finished with
          | call finished =>
            cases finished
            cases rest with
            | cons sent rest =>
              cases rest
              exact sent.2 held lease (by simp [closedDescriptor]) kept

theorem signal_preserves_existing_lease (names : KernelNames) (descriptor held : Fd) (lease : Nat)
    (kind : GroupSignal) (before after : KernelState)
    (trace : List (Event PidfdEffects.Operation)) (result : SysResult Unit)
    (live : LiveLease before held lease)
    (execution : Executes (PidfdEffects.signal descriptor kind) trace result)
    (observed : Observes (Step names) before trace after) : LiveLease after held lease := by
  unfold PidfdEffects.signal at execution
  split at execution
  · cases execution; cases observed; exact live
  · cases execution with
    | call finished =>
      cases finished
      cases observed with
      | cons step rest =>
        cases rest
        exact step.2 held lease (by simp [closedDescriptor]) live

theorem open_io_preserves_existing_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (group : Pgid) (held : Fd) (lease : Nat)
    (before after : world) (result : SysResult Fd)
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.openProcessGroupLeader group) before result after) :
    LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpretValue_refines io
    (fun before operation result after => Step names (kernel before) operation result (kernel after))
    PidfdEffects.invoke (fun executed => ⟨native.raw executed, frames.pidfd executed⟩)
    (PidfdEffects.openLeader group) before after result execution
  have projected : Observes (Step names) (kernel before) trace (kernel after) := by
    exact Ownership.project_observations kernel (Step names) before after trace observed
  exact open_preserves_existing_lease names group held lease _ _ trace result live executed projected

theorem open_io_allocates_unused_descriptor (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (group : Pgid) (descriptor : Fd) (before after : world)
    (execution : io.execute (Posix.openProcessGroupLeader group) before (.ok descriptor) after) :
    (kernel before).pidfds descriptor = none := by
  obtain ⟨trace, executed, observed⟩ := Program.interpretValue_refines io
    (fun before operation result after => PidfdNativeStep names (kernel before) operation result (kernel after))
    PidfdEffects.invoke native.raw (PidfdEffects.openLeader group) before after (.ok descriptor) execution
  rw [PidfdEffects.open_success_pinned group descriptor trace executed] at observed
  cases observed with
  | cons opened rest =>
    obtain ⟨identity, lease, current, sameGroup, fresh, rest⟩ := opened
    exact fresh

theorem close_io_preserves_other_lease (io : MonadSemantics IO world) (kernel : world → KernelState)
    (frames : NativeFrames io kernel) (descriptor held : Fd) (lease : Nat)
    (before after : world) (result : SysResult Unit)
    (different : held ≠ descriptor) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.close descriptor) before result after) :
    LiveLease (kernel after) held lease := by
  unfold Posix.close at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · exact frames.close execution held lease (by simpa) live

theorem probe_io_preserves_existing_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (descriptor held : Fd) (lease : Nat)
    (before after : world) (result : SysResult Bool) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.pidfdGroupIsAlive descriptor) before result after) :
    LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpretValue_refines io
    (fun before operation result after => Step names (kernel before) operation result (kernel after))
    PidfdEffects.invoke (fun executed => ⟨native.raw executed, frames.pidfd executed⟩)
    (PidfdEffects.probe descriptor) before after result execution
  exact probe_preserves_existing_lease names descriptor held lease _ _ trace result live executed
    (Ownership.project_observations kernel (Step names) before after trace observed)

theorem signal_io_preserves_existing_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (descriptor held : Fd) (lease : Nat) (kind : GroupSignal)
    (before after : world) (result : SysResult Unit) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.signalPidfdGroup descriptor kind) before result after) :
    LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpretValue_refines io
    (fun before operation result after => Step names (kernel before) operation result (kernel after))
    PidfdEffects.invoke (fun executed => ⟨native.raw executed, frames.pidfd executed⟩)
    (PidfdEffects.signal descriptor kind) before after result execution
  exact signal_preserves_existing_lease names descriptor held lease kind _ _ trace result live executed
    (Ownership.project_observations kernel (Step names) before after trace observed)

theorem abort_io_preserves_other_lease (io : MonadSemantics IO world)
    (kernel : world → KernelState) (frames : NativeFrames io kernel)
    (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) (held : Fd) (lease : Nat)
    (before after : world) (returned : CustodyEffects.Checked (AdmissionEffects.abortProgram inventory token))
    (live : LiveLease (kernel before) held lease)
    (other : ∀ entry, inventory.findToken? token = some entry → held ≠ entry.leaderHandle)
    (execution : io.execute ((AdmissionEffects.abortProgram inventory token).interpret AdmissionEffects.invoke)
      before returned after) : LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (AdmissionEffects.invoke operation) before result after)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed
  clear resultEq returned
  unfold AdmissionEffects.abortProgram at executed
  split at executed
  · cases executed; cases observed; exact live
  · split at executed
    · cases executed; cases observed; exact live
    · split at executed
      · cases executed; cases observed; exact live
      · rename_i pair removed next removedEntry
        have different := other removed (inventory.remove_returns_lookup next token removed removedEntry)
        cases executed with
        | call finished =>
          dsimp only at finished
          split at finished <;> cases finished
          all_goals
            cases observed with
            | cons closed rest =>
              cases rest
              exact close_io_preserves_other_lease io kernel frames removed.leaderHandle held lease
                _ _ _ different live closed

theorem release_io_preserves_other_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (held : Fd) (lease : Nat) (before after : world)
    (returned : CustodyEffects.Checked (GroupEffects.releaseProgram inventory token))
    (live : LiveLease (kernel before) held lease)
    (other : ∀ entry, inventory.findToken? token = some entry → held ≠ entry.leaderHandle)
    (execution : io.execute ((GroupEffects.releaseProgram inventory token).interpret GroupEffects.invoke)
      before returned after) : LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (GroupEffects.invoke operation) before result after)
    GroupEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed
  clear resultEq returned
  unfold GroupEffects.releaseProgram at executed
  split at executed
  · cases executed; cases observed; exact live
  · rename_i candidate entry lookup
    split at executed
    · cases executed; cases observed; exact live
    · cases executed with
      | call finished =>
        rename_i tail result
        cases observed with
        | cons probed rest =>
          have kept := probe_io_preserves_existing_lease io names kernel native frames entry.leaderHandle held lease
            _ _ result live probed
          cases result with
          | error error => cases finished; cases rest; exact kept
          | ok alive =>
            cases alive with
            | true => cases finished; cases rest; exact kept
            | false =>
              dsimp only at finished
              split at finished
              · cases finished; cases rest; exact kept
              · rename_i pair removed next removedEntry
                have different := other removed (inventory.remove_returns_lookup next token removed removedEntry)
                cases finished with
                | call finished =>
                  dsimp only at finished
                  split at finished <;> cases finished
                  all_goals
                    cases rest with
                    | cons closed rest =>
                      cases rest
                      exact close_io_preserves_other_lease io kernel frames removed.leaderHandle held lease
                        _ _ _ different kept closed

theorem register_io_preserves_existing_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (held : Fd) (lease : Nat) (before after : world)
    (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before returned after) : LiveLease (kernel after) held lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (AdmissionEffects.invoke operation) before result after)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed
  clear resultEq returned
  unfold AdmissionEffects.registerProgram at executed
  split at executed
  · cases executed; cases observed; exact live
  · split at executed
    · cases executed; cases observed; exact live
    · split at executed
      · cases executed; cases observed; exact live
      · cases executed with
        | call finished =>
          rename_i offered offeredToken tail result
          cases observed with
          | cons opened rest =>
            have kept := open_io_preserves_existing_lease io names kernel native frames group.value held lease
              _ _ result live opened
            cases result with
            | error error => cases finished; cases rest; exact kept
            | ok descriptor =>
              have fresh := open_io_allocates_unused_descriptor io names kernel native group.value descriptor _ _ opened
              have different : held ≠ descriptor := by
                intro same
                rw [← same, live.1] at fresh
                cases fresh
              dsimp only at finished
              split at finished
              · cases finished with
                | call finished =>
                  cases finished
                  cases rest with
                  | cons closed rest =>
                    cases rest
                    exact close_io_preserves_other_lease io kernel frames descriptor held lease _ _ _ different kept closed
              · cases finished; cases rest; exact kept

structure InventoryOwnership (inventory : RegistrationInventory daemonPid) (state : KernelState) : Prop where
  live : ∀ entry, entry ∈ inventory.ownedGroups.registry.values → ∃ lease, LiveLease state entry.leaderHandle lease
  distinct : ∀ left right, left ∈ inventory.ownedGroups.registry.values → right ∈ inventory.ownedGroups.registry.values →
    left.leaderHandle = right.leaderHandle → left.token = right.token

theorem InventoryOwnership.frame (inventory : RegistrationInventory daemonPid) (before after : KernelState)
    (owned : InventoryOwnership inventory before) (retained : RetainsExcept [] before after) :
    InventoryOwnership inventory after := by
  constructor
  · intro entry member
    obtain ⟨lease, live⟩ := owned.live entry member
    exact ⟨lease, retained entry.leaderHandle lease (by simp) live⟩
  · exact owned.distinct

theorem InventoryOwnership.confirm (inventory next : RegistrationInventory daemonPid) (state : KernelState)
    (token : RegistrationToken) (owned : InventoryOwnership inventory state)
    (confirmed : inventory.confirm token = .ok next) : InventoryOwnership next state := by
  constructor
  · intro entry member
    obtain ⟨original, previous, same⟩ := RegistrySource.confirm_origin inventory next token entry confirmed member
    obtain ⟨lease, live⟩ := owned.live original previous
    exact ⟨lease, same.2.2 ▸ live⟩
  · intro left right leftMember rightMember equalHandles
    obtain ⟨oldLeft, oldLeftMember, leftIdentity⟩ := RegistrySource.confirm_origin inventory next token left confirmed leftMember
    obtain ⟨oldRight, oldRightMember, rightIdentity⟩ := RegistrySource.confirm_origin inventory next token right confirmed rightMember
    have same := owned.distinct oldLeft oldRight oldLeftMember oldRightMember
      (leftIdentity.2.2.trans (equalHandles.trans rightIdentity.2.2.symm))
    exact leftIdentity.1.symm.trans (same.trans rightIdentity.1)

theorem InventoryOwnership.remove (inventory next : RegistrationInventory daemonPid) (before after : KernelState)
    (token : RegistrationToken) (removed : BoundProcessGroup) (owned : InventoryOwnership inventory before)
    (removal : inventory.remove token = .ok (removed, next))
    (retained : RetainsExcept [removed.leaderHandle] before after) : InventoryOwnership next after := by
  have lookup := inventory.remove_returns_lookup next token removed removal
  have removedMember : removed ∈ inventory.ownedGroups.registry.values := List.mem_of_find?_eq_some lookup
  have removedToken : removed.token = token := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) lookup)
  have gone := inventory.remove_token_absent next token removed removal
  constructor
  · intro entry member
    have previous := RegistrySource.remove_origin inventory next token removed entry removal member
    have noToken : entry.token ≠ token := by
      intro same
      exact List.find?_eq_none.mp gone entry member (by simp [same])
    have different : entry.leaderHandle ≠ removed.leaderHandle := by
      intro same
      exact noToken ((owned.distinct entry removed previous removedMember same).trans removedToken)
    obtain ⟨lease, live⟩ := owned.live entry previous
    exact ⟨lease, retained entry.leaderHandle lease (by simpa) live⟩
  · intro left right leftMember rightMember same
    exact owned.distinct left right
      (RegistrySource.remove_origin inventory next token removed left removal leftMember)
      (RegistrySource.remove_origin inventory next token removed right removal rightMember) same

theorem empty_inventory_ownership (guard daemon : Pid) (state : KernelState) :
    InventoryOwnership (RegistrationInventory.empty guard daemon) state := by
  constructor
  · intro entry member
    simp [RegistrationInventory.empty, OwnedGroups.empty, GroupRegistry.empty_values] at member
  · intro left right member
    simp [RegistrationInventory.empty, OwnedGroups.empty, GroupRegistry.empty_values] at member

private theorem register_values (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (descriptor : Fd) (token : RegistrationToken)
    (registered : inventory.register group descriptor = .ok (token, next)) :
    next.ownedGroups.registry.values = inventory.ownedGroups.registry.values ++
      [⟨token, group, descriptor, .tentative⟩] := by
  unfold RegistrationInventory.register at registered
  split at registered
  · contradiction
  · dsimp only at registered
    split at registered
    · contradiction
    · rename_i groups added
      cases registered
      exact OwnedGroups.register_values _ _ _ added

theorem open_io_creates_live_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (group : Pgid) (descriptor : Fd) (before after : world)
    (execution : io.execute (Posix.openProcessGroupLeader group) before (.ok descriptor) after) :
    ∃ identity lease, (kernel before).currentPid group = some identity ∧
      names.groupOfLease lease = identity ∧ LiveLease (kernel after) descriptor lease := by
  obtain ⟨trace, executed, observed⟩ := Program.interpretValue_refines io
    (fun before operation result after => PidfdNativeStep names (kernel before) operation result (kernel after))
    PidfdEffects.invoke native.raw (PidfdEffects.openLeader group) before after (.ok descriptor) execution
  have source := observed
  rw [PidfdEffects.open_success_pinned group descriptor trace executed] at source
  have selected : ∃ identity, (kernel before).currentPid group = some identity := by
    cases source with
    | cons opened rest =>
      obtain ⟨identity, lease, selected, rest⟩ := opened
      exact ⟨identity, selected⟩
  obtain ⟨identity, selected⟩ := selected
  obtain ⟨lease, same, binding, active, fresh⟩ := Ownership.open_refines_exact_identity names
    _ _ group descriptor identity trace selected executed
    (Ownership.project_observations kernel (PidfdNativeStep names) before after trace observed)
  exact ⟨identity, lease, selected, same, binding, active⟩

theorem register_success_preserves_inventory_ownership (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (before after : world)
    (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (owned : InventoryOwnership inventory (kernel before))
    (success : returned.val = .registered token next)
    (execution : io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before returned after) : InventoryOwnership next (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (AdmissionEffects.invoke operation) before result after)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  rw [success] at executed
  obtain ⟨descriptor, registered, traceEq⟩ := AdmissionEffects.register_success_acquires inventory next group token trace executed
  rw [traceEq] at observed
  have opened : io.execute (Posix.openProcessGroupLeader group.value) before (.ok descriptor) after := by
    cases observed with | cons opened rest => cases rest; exact opened
  have fresh := open_io_allocates_unused_descriptor io names kernel native group.value descriptor _ _ opened
  obtain ⟨identity, lease, selected, identityEq, addedLive⟩ := open_io_creates_live_lease io names kernel native group.value descriptor _ _ opened
  have values := register_values inventory next group descriptor token registered
  have different : ∀ entry, entry ∈ inventory.ownedGroups.registry.values → entry.leaderHandle ≠ descriptor := by
    intro entry member same
    obtain ⟨heldLease, live⟩ := owned.live entry member
    have binding := live.1
    rw [same, fresh] at binding
    cases binding
  constructor
  · intro entry member
    rw [values] at member
    rcases List.mem_append.mp member with previous | newest
    · obtain ⟨heldLease, live⟩ := owned.live entry previous
      exact ⟨heldLease, register_io_preserves_existing_lease io names kernel native frames inventory group
        entry.leaderHandle heldLease before after returned live execution⟩
    · cases List.mem_singleton.mp newest
      exact ⟨lease, addedLive⟩
  · intro left right leftMember rightMember same
    rw [values] at leftMember rightMember
    rcases List.mem_append.mp leftMember with leftPrevious | leftNew
    · rcases List.mem_append.mp rightMember with rightPrevious | rightNew
      · exact owned.distinct left right leftPrevious rightPrevious same
      · cases List.mem_singleton.mp rightNew
        exact False.elim (different left leftPrevious same)
    · cases List.mem_singleton.mp leftNew
      rcases List.mem_append.mp rightMember with rightPrevious | rightNew
      · exact False.elim (different right rightPrevious same.symm)
      · cases List.mem_singleton.mp rightNew
        rfl

def registeredInventory (initial : RegistrationInventory daemonPid) :
    AdmissionEffects.RegisterResult daemonPid → RegistrationInventory daemonPid
  | .registered _ next => next
  | .rejected _ | .inventoryError _ => initial

theorem register_io_preserves_inventory_ownership (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (before after : world)
    (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before returned after) : InventoryOwnership (registeredInventory inventory returned.val) (kernel after) := by
  cases resultEq : returned.val with
  | registered token next =>
    exact register_success_preserves_inventory_ownership io names kernel native frames inventory next group token
      before after returned owned resultEq execution
  | rejected error =>
    apply owned.frame _ _ _
    intro held lease different live
    exact register_io_preserves_existing_lease io names kernel native frames inventory group held lease
      before after returned live execution
  | inventoryError error =>
    apply owned.frame _ _ _
    intro held lease different live
    exact register_io_preserves_existing_lease io names kernel native frames inventory group held lease
      before after returned live execution

def abortRemaining : AdmissionEffects.AbortResult daemonPid → Option (RegistrationInventory daemonPid)
  | .aborted next | .closeFailed next => some next
  | .rejected _ | .ownershipError _ => none

private theorem abort_removes_if_changed (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event AdmissionEffects.Operation))
    (result : AdmissionEffects.AbortResult daemonPid)
    (execution : Executes (AdmissionEffects.abortProgram inventory token) trace result)
    (changed : abortRemaining result = some next) :
    ∃ removed, inventory.remove token = .ok (removed, next) := by
  unfold AdmissionEffects.abortProgram at execution
  split at execution
  · cases execution; cases changed
  · split at execution
    · cases execution; cases changed
    · split at execution
      · cases execution; cases changed
      · cases execution with
        | call finished =>
          dsimp only at finished
          split at finished <;> cases finished
          all_goals
            cases changed
            exact ⟨_, by assumption⟩

def releaseRemaining : GroupEffects.ReleaseResult daemonPid → Option (RegistrationInventory daemonPid)
  | .released next | .closeFailed next => some next
  | .alive | .rejected _ | .ownershipError _ => none

private theorem release_removes_if_changed (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event GroupEffects.Operation))
    (result : GroupEffects.ReleaseResult daemonPid)
    (execution : Executes (GroupEffects.releaseProgram inventory token) trace result)
    (changed : releaseRemaining result = some next) :
    ∃ removed, inventory.remove token = .ok (removed, next) := by
  unfold GroupEffects.releaseProgram at execution
  split at execution
  · cases execution; cases changed
  · split at execution
    · cases execution; cases changed
    · cases execution with
      | call finished =>
        rename_i tail probed
        cases probed with
        | error error => cases finished; cases changed
        | ok alive =>
          cases alive with
          | true => cases finished; cases changed
          | false =>
            dsimp only at finished
            split at finished
            · cases finished; cases changed
            · cases finished with
              | call finished =>
                dsimp only at finished
                split at finished <;> cases finished
                all_goals
                  cases changed
                  exact ⟨_, by assumption⟩

private theorem abort_unchanged_is_pure (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event AdmissionEffects.Operation))
    (result : AdmissionEffects.AbortResult daemonPid)
    (execution : Executes (AdmissionEffects.abortProgram inventory token) trace result)
    (unchanged : abortRemaining result = none) : trace = [] := by
  unfold AdmissionEffects.abortProgram at execution
  split at execution
  · cases execution; rfl
  · split at execution
    · cases execution; rfl
    · split at execution
      · cases execution; rfl
      · cases execution with
        | call finished =>
          dsimp only at finished
          split at finished <;> cases finished <;> cases unchanged

private def nonClosing : {α : Type} → GroupEffects.Operation α → Prop
  | _, .close _ => False
  | _, _ => True

private theorem release_unchanged_does_not_close (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event GroupEffects.Operation))
    (result : GroupEffects.ReleaseResult daemonPid)
    (execution : Executes (GroupEffects.releaseProgram inventory token) trace result)
    (unchanged : releaseRemaining result = none) : ∀ event ∈ trace, nonClosing event.operation := by
  unfold GroupEffects.releaseProgram at execution
  split at execution
  · cases execution; simp
  · split at execution
    · cases execution; simp
    · cases execution with
      | call finished =>
        rename_i tail probed
        cases probed with
        | error error => cases finished; simp [nonClosing]
        | ok alive =>
          cases alive with
          | true => cases finished; simp [nonClosing]
          | false =>
            dsimp only at finished
            split at finished
            · cases finished; simp [nonClosing]
            · cases finished with
              | call finished =>
                dsimp only at finished
                split at finished <;> cases finished <;> cases unchanged

private theorem nonclosing_observations_preserve (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (held : Fd) (lease : Nat) (before after : world)
    (trace : List (Event GroupEffects.Operation))
    (observed : Observes (fun before operation result after =>
      io.execute (GroupEffects.invoke operation) before result after) before trace after)
    (safe : ∀ event ∈ trace, nonClosing event.operation)
    (live : LiveLease (kernel before) held lease) : LiveLease (kernel after) held lease := by
  induction observed with
  | nil => exact live
  | @cons before α operation result middle tail after ran rest ih =>
    apply ih
    · intro event member
      exact safe event (List.mem_cons_of_mem _ member)
    · have current := safe ⟨_, operation, result⟩ (by simp)
      cases operation with
      | close entry => cases current
      | probe entry =>
        exact probe_io_preserves_existing_lease io names kernel native frames
          entry.leaderHandle held lease _ _ result live ran
      | signal entry kind =>
        exact signal_io_preserves_existing_lease io names kernel native frames
          entry.leaderHandle held lease _ _ _ result live ran

theorem abort_io_preserves_inventory_ownership (io : MonadSemantics IO world)
    (kernel : world → KernelState) (frames : NativeFrames io kernel)
    (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) (before after : world)
    (returned : CustodyEffects.Checked (AdmissionEffects.abortProgram inventory token))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((AdmissionEffects.abortProgram inventory token).interpret AdmissionEffects.invoke)
      before returned after) : InventoryOwnership ((abortRemaining returned.val).getD inventory) (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (AdmissionEffects.invoke operation) before result after)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  cases changed : abortRemaining returned.val with
  | none =>
    rw [abort_unchanged_is_pure inventory token trace returned.val executed changed] at observed
    cases observed
    exact owned
  | some next =>
    obtain ⟨removed, removal⟩ := abort_removes_if_changed inventory next token trace returned.val executed changed
    apply owned.remove inventory next _ _ token removed removal
    intro held lease notClosed live
    apply abort_io_preserves_other_lease io kernel frames inventory token held lease before after returned live _ execution
    intro entry lookup
    have same := (inventory.remove_returns_lookup next token removed removal).symm.trans lookup
    cases Option.some.inj same
    simpa using notClosed

theorem release_io_preserves_inventory_ownership (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (before after : world)
    (returned : CustodyEffects.Checked (GroupEffects.releaseProgram inventory token))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((GroupEffects.releaseProgram inventory token).interpret GroupEffects.invoke)
      before returned after) : InventoryOwnership ((releaseRemaining returned.val).getD inventory) (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (GroupEffects.invoke operation) before result after)
    GroupEffects.invoke (fun ran => ran) _ before after returned execution
  cases changed : releaseRemaining returned.val with
  | none =>
    apply owned.frame _ _ _
    intro held lease notClosed live
    exact nonclosing_observations_preserve io names kernel native frames held lease before after trace observed
      (release_unchanged_does_not_close inventory token trace returned.val executed changed) live
  | some next =>
    obtain ⟨removed, removal⟩ := release_removes_if_changed inventory next token trace returned.val executed changed
    apply owned.remove inventory next _ _ token removed removal
    intro held lease notClosed live
    apply release_io_preserves_other_lease io names kernel native frames inventory token held lease before after returned live _ execution
    intro entry lookup
    have same := (inventory.remove_returns_lookup next token removed removal).symm.trans lookup
    cases Option.some.inj same
    simpa using notClosed

structure WriteFrames (io : MonadSemantics IO world) (kernel : world → KernelState) : Prop where
  raw : ∀ {descriptor bytes offset count before after result},
    io.execute (Posix.Native.writeRaw descriptor bytes offset count) before result after →
      RetainsExcept [] (kernel before) (kernel after)

theorem write_all_io_preserves_existing_lease (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (kernel : world → KernelState) (frames : WriteFrames io kernel) (descriptor : Fd) (bytes : ByteArray)
    (held : Fd) (lease : Nat) (before after : world) (result : SysResult Unit)
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.writeAll descriptor bytes) before result after) : LiveLease (kernel after) held lease := by
  unfold Posix.writeAll at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · obtain ⟨writtenAt, written, writing, projected⟩ := io.bind_inv execution
    cases (io.pure_inv projected).2
    have leaf : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
        io.execute (WriteEffects.invoke operation) before result after →
        LiveLease (kernel before) held lease → LiveLease (kernel after) held lease := by
      intro α operation before after result ran live
      cases operation with
      | write descriptor bytes offset count => exact frames.raw ran held lease (by simp) live
    obtain ⟨trace, executed, observed⟩ := Machine.interpret_refines io runtime
      (fun before _ _ after => LiveLease (kernel before) held lease → LiveLease (kernel after) held lease)
      (WriteEffects.machine descriptor bytes) WriteEffects.invoke leaf 0 before after written writing
    exact observes_preserves _ (fun state => LiveLease (kernel state) held lease)
      (fun previous step => step previous) live observed

theorem send_io_preserves_existing_lease (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (kernel : world → KernelState) (frames : WriteFrames io kernel) (descriptor : Fd) (response : Response)
    (held : Fd) (lease : Nat) (before after : world)
    (returned : CustodyEffects.Checked (SendEffects.program descriptor response))
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute ((SendEffects.program descriptor response).interpret SendEffects.invoke)
      before returned after) : LiveLease (kernel after) held lease := by
  have leaf : ∀ {α} {operation : SendEffects.Operation α} {before after result},
      io.execute (SendEffects.invoke operation) before result after →
      LiveLease (kernel before) held lease → LiveLease (kernel after) held lease := by
    intro α operation before after result ran live
    cases operation with
    | write descriptor bytes =>
      exact write_all_io_preserves_existing_lease io runtime kernel frames descriptor bytes held lease _ _ result live ran
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before _ _ after => LiveLease (kernel before) held lease → LiveLease (kernel after) held lease)
    SendEffects.invoke leaf _ before after returned execution
  exact observes_preserves _ (fun state => LiveLease (kernel state) held lease)
    (fun previous step => step previous) live observed

theorem signal_program_io_preserves_inventory_ownership (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (kind : ManagedSignal) (before after : world)
    (returned : CustodyEffects.Checked (GroupEffects.signalProgram inventory token kind))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((GroupEffects.signalProgram inventory token kind).interpret GroupEffects.invoke)
      before returned after) : InventoryOwnership inventory (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (GroupEffects.invoke operation) before result after)
    GroupEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed
  clear resultEq returned
  unfold GroupEffects.signalProgram at executed
  split at executed
  · cases executed; cases observed; exact owned
  · rename_i candidate entry lookup
    split at executed
    · cases executed; cases observed; exact owned
    · cases executed with
      | call finished =>
        rename_i phase confirmed tail result
        cases observed with
        | cons sent rest =>
          rename_i sentAt
          have retains : RetainsExcept [] (kernel before) (kernel sentAt) := by
            intro held lease notClosed live
            exact signal_io_preserves_existing_lease io names kernel native frames entry.leaderHandle held lease
              _ _ _ result live sent
          cases result with
          | ok ignored => cases finished; cases rest; exact owned.frame _ _ _ retains
          | error error =>
            dsimp only at finished
            split at finished <;> cases finished <;> cases rest <;> exact owned.frame _ _ _ retains

private theorem respond_preserves_inventory (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (kernel : world → KernelState) (writes : WriteFrames io kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (response : Response)
    (before after : world) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (outcome : CustodyEffects.Outcome daemonPid)
    (owned : InventoryOwnership inventory (kernel before))
    (execution : Executes (CustodyEffects.respond descriptor inventory response) trace outcome)
    (observed : Observes (fun before operation result after =>
      io.execute (CustodyEffects.invoke operation) before result after) before trace after) :
    InventoryOwnership (RegistrySource.outcomeInventory outcome) (kernel after) := by
  cases execution with
  | call finished =>
    cases observed with
    | cons sent rest =>
      have frame := fun held lease (live : LiveLease (kernel before) held lease) =>
        send_io_preserves_existing_lease io runtime kernel writes descriptor response held lease _ _ _ live sent
      dsimp only at finished
      split at finished <;> cases finished <;> cases rest
      all_goals
        apply owned.frame _ _ _
        intro held lease notClosed live
        exact frame held lease live

private theorem confirm_preserves_inventory (inventory next : RegistrationInventory daemonPid) (state : KernelState)
    (token : RegistrationToken) (owned : InventoryOwnership inventory state)
    (confirmed : AdmissionEffects.confirmProgram inventory token = .confirmed next) : InventoryOwnership next state := by
  unfold AdmissionEffects.confirmProgram at confirmed
  split at confirmed
  · contradiction
  · split at confirmed
    · cases confirmed; exact owned
    · split at confirmed
      · contradiction
      · cases confirmed
        exact owned.confirm _ _ _ token (by assumption)

theorem custody_io_preserves_inventory_ownership (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (names : KernelNames) (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (writes : WriteFrames io kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (before after : world) (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      before returned after) : InventoryOwnership (RegistrySource.outcomeInventory returned.val) (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (CustodyEffects.invoke operation) before result after)
    CustodyEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed ⊢
  clear resultEq returned
  cases request with
  | ping => cases executed; cases observed; exact owned
  | register group =>
    cases executed with
    | call finished =>
      rename_i tail registered
      cases observed with
      | cons registering rest =>
        have nextOwned := register_io_preserves_inventory_ownership io names kernel native frames inventory group
          _ _ registered owned registering
        dsimp only at finished
        generalize changed : registered.val = result at finished nextOwned
        cases result
        all_goals exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
  | confirm token =>
    simp only [CustodyEffects.program] at executed
    split at executed
    · rename_i next confirmed
      exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _
        (confirm_preserves_inventory inventory next _ token owned confirmed) executed observed
    · exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ owned executed observed
    · exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ owned executed observed
  | abort token =>
    cases executed with
    | call finished =>
      rename_i tail aborted
      cases observed with
      | cons aborting rest =>
        have nextOwned := abort_io_preserves_inventory_ownership io kernel frames inventory token _ _ aborted owned aborting
        dsimp only at finished
        generalize changed : aborted.val = result at finished nextOwned
        cases result with
        | closeFailed next => cases finished; cases rest; exact nextOwned
        | aborted next => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
        | rejected error => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
        | ownershipError error => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
  | signal token kind =>
    cases executed with
    | call finished =>
      rename_i tail signaled
      cases observed with
      | cons signaling rest =>
        have nextOwned := signal_program_io_preserves_inventory_ownership io names kernel native frames inventory token kind
          _ _ signaled owned signaling
        dsimp only at finished
        split at finished
        all_goals exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
  | release token =>
    cases executed with
    | call finished =>
      rename_i tail released
      cases observed with
      | cons releasing rest =>
        have nextOwned := release_io_preserves_inventory_ownership io names kernel native frames inventory token
          _ _ released owned releasing
        dsimp only at finished
        generalize changed : released.val = result at finished nextOwned
        cases result with
        | closeFailed next => cases finished; cases rest; exact nextOwned
        | alive => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
        | released next => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
        | rejected error => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest
        | ownershipError error => exact respond_preserves_inventory io runtime kernel writes _ _ _ _ _ _ _ nextOwned finished rest

end Process.RegistryRetention
