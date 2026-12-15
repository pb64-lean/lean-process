module

public import ProcessGuard.GroupEffects
public import ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects
import all ProcessGuard.CustodyEffects
import all ProcessGuard.Posix

public section

/-!
Resource identities are kernel-object identities, not reusable descriptor or PID
numbers. Native observations below are explicit Linux boundary assumptions.
Library control safety is proved for all traces satisfying those individual
operation contracts; no native operation or callback is assumed to terminate.
-/

namespace Process.Ownership

open ProcessGuard ProcessGuard.Posix Process.Effect

structure KernelNames where
  groupOfLease : Nat → Nat

structure KernelState where
  currentPid : UInt32 → Option Nat
  pidfds : Fd → Option Nat
  rootReaped : Nat → Bool
  groupAlive : Nat → Bool
  leaseRetired : Nat → Bool

/--
Ambient scheduling may change liveness and reuse unprotected fd numbers. An
empty exact group cannot be recreated after its original leader is reaped.
Before reaping, false-to-true group transitions are deliberately permitted.
-/
structure KernelAdvance (ownedDescriptors : List Fd) (before after : KernelState) : Prop where
  retained : ∀ descriptor, descriptor ∈ ownedDescriptors → after.pidfds descriptor = before.pidfds descriptor
  retainedLease : ∀ descriptor lease, descriptor ∈ ownedDescriptors →
    before.pidfds descriptor = some lease → before.leaseRetired lease = false →
    after.leaseRetired lease = false
  reaped : ∀ identity, before.rootReaped identity = true → after.rootReaped identity = true
  absent : ∀ identity, before.rootReaped identity = true → before.groupAlive identity = false →
    after.groupAlive identity = false
  retired : ∀ lease, before.leaseRetired lease = true → after.leaseRetired lease = true
  unreapedPid : ∀ pid identity, before.currentPid pid = some identity →
    before.rootReaped identity = false → after.rootReaped identity = false →
    after.currentPid pid = some identity

theorem KernelAdvance.refl (owned : List Fd) (state : KernelState) : KernelAdvance owned state state :=
  ⟨by intros; rfl, by intros; assumption, by intros; assumption, by intros; assumption,
    by intros; assumption, by intros; assumption⟩

theorem KernelAdvance.trans (owned : List Fd) (first middle last : KernelState)
    (left : KernelAdvance owned first middle) (right : KernelAdvance owned middle last) :
    KernelAdvance owned first last := by
  constructor
  · intro descriptor held
    exact (right.retained descriptor held).trans (left.retained descriptor held)
  · intro descriptor lease held bound active
    exact right.retainedLease descriptor lease held
      ((left.retained descriptor held).trans bound) (left.retainedLease descriptor lease held bound active)
  · intro identity reaped
    exact right.reaped identity (left.reaped identity reaped)
  · intro identity reaped absent
    exact right.absent identity (left.reaped identity reaped) (left.absent identity reaped absent)
  · intro lease retired
    exact right.retired lease (left.retired lease retired)
  · intro pid identity bound active remains
    have middleActive : middle.rootReaped identity = false := by
      cases state : middle.rootReaped identity
      · rfl
      · have impossible := right.reaped identity state
        rw [remains] at impossible
        cases impossible
    exact right.unreapedPid pid identity (left.unreapedPid pid identity bound active middleActive)
      middleActive remains

def KernelState.retire (state : KernelState) (lease : Nat) : KernelState :=
  { state with leaseRetired := fun candidate => if candidate = lease then true else state.leaseRetired candidate }

/--
Individual native syscall meanings. `close` consumes the owned lease on every
returned diagnostic; ambient fd reuse cannot revive that lease. The relevant
ESRCH case is exactly signal zero with PIDFD_SIGNAL_PROCESS_GROUP.
-/
def PidfdNativeStep (names : KernelNames) :
    {α : Type} → KernelState → PidfdEffects.Operation α → α → KernelState → Prop
  | _, before, .open pid, result, after =>
      match result with
      | .error _ => KernelAdvance [] before after
      | .ok descriptor => ∃ identity lease,
          before.currentPid pid = some identity ∧ names.groupOfLease lease = identity ∧
          before.pidfds descriptor = none ∧
          (∀ occupied, before.pidfds occupied ≠ some lease) ∧
          before.leaseRetired lease = false ∧ after.leaseRetired lease = false ∧
          after.pidfds descriptor = some lease ∧ KernelAdvance [] before after
  | _, before, .pollExit descriptor, _, after =>
      KernelAdvance [descriptor] before after
  | _, before, .send descriptor number flags, result, after =>
      match result with
      | .ok () =>
          if flags = Constants.pidfdSignalProcessGroup then
            ∃ lease, before.pidfds descriptor = some lease ∧
              before.groupAlive (names.groupOfLease lease) = true ∧
              KernelAdvance [descriptor] before after
          else KernelAdvance [descriptor] before after
      | .error error =>
          if number = 0 ∧ flags = Constants.pidfdSignalProcessGroup ∧ error = Errno.noSuchProcess then
            ∃ lease, before.pidfds descriptor = some lease ∧
              before.groupAlive (names.groupOfLease lease) = false ∧
              KernelAdvance [descriptor] before after
          else KernelAdvance [descriptor] before after
  | _, before, .close descriptor, _, after =>
      match before.pidfds descriptor with
      | some lease => KernelAdvance [] (before.retire lease) after
      | none => KernelAdvance [] before after

private theorem close_owned (names : KernelNames) (descriptor : Fd) (lease : Nat)
    (before after : KernelState) (result : SysResult Unit)
    (owned : before.pidfds descriptor = some lease)
    (observation : PidfdNativeStep names before (.close descriptor) result after) :
    KernelAdvance [] (before.retire lease) after := by
  simpa only [PidfdNativeStep, owned] using observation

/-- The supervisor adapters expand to their actual checked native programs. -/
def GroupNativeStep (names : KernelNames) :
    {α : Type} → KernelState → GroupEffects.Operation α → α → KernelState → Prop
  | _, before, .probe entry, result, after => ∃ nativeTrace,
      Executes (PidfdEffects.probe entry.leaderHandle) nativeTrace result ∧
      Observes (PidfdNativeStep names) before nativeTrace after
  | _, before, .signal entry kind, result, after => ∃ nativeTrace,
      Executes (PidfdEffects.signal entry.leaderHandle
        (match kind with | .term => .term | .kill => .kill)) nativeTrace result ∧
      Observes (PidfdNativeStep names) before nativeTrace after
  | _, before, .close entry, result, after =>
      PidfdNativeStep names before (.close entry.leaderHandle) result after

def AdmissionNativeStep (names : KernelNames) :
    {α : Type} → KernelState → AdmissionEffects.Operation α → α → KernelState → Prop
  | _, before, .open group, result, after => ∃ nativeTrace,
      Executes (PidfdEffects.openLeader group.value) nativeTrace result ∧
      Observes (PidfdNativeStep names) before nativeTrace after
  | _, before, .close descriptor, result, after =>
      PidfdNativeStep names before (.close descriptor) result after

/-- Acquisition binds a fresh lease to the exact kernel identity at the requested PID. -/
theorem open_refines_exact_identity
    (names : KernelNames) (before after : KernelState) (group : Pgid)
    (descriptor : Fd) (identity : Nat) (trace : List (Event PidfdEffects.Operation))
    (current : before.currentPid group = some identity)
    (execution : Executes (PidfdEffects.openLeader group) trace (.ok descriptor))
    (observations : Observes (PidfdNativeStep names) before trace after) :
    ∃ lease, names.groupOfLease lease = identity ∧ after.pidfds descriptor = some lease ∧
      after.leaseRetired lease = false ∧
      (∀ occupied, before.pidfds occupied ≠ some lease) := by
  rw [PidfdEffects.open_success_pinned _ _ _ execution] at observations
  cases observations with
  | cons opened rest =>
    obtain ⟨actualIdentity, lease, selected, exactIdentity, _, fresh, _, active, binding, _⟩ := opened
    rw [current] at selected
    cases Option.some.inj selected
    cases rest with
    | cons probed rest =>
      cases rest
      simp only [PidfdNativeStep, ite_true] at probed
      obtain ⟨actualLease, selectedLease, _, advance⟩ := probed
      rw [binding] at selectedLease
      cases Option.some.inj selectedLease
      exact ⟨lease, exactIdentity, (advance.retained _ (by simp)).trans binding,
        advance.retainedLease _ _ (by simp) binding active, fresh⟩

/-- Production REGISTER couples the returned token to the newly acquired kernel lease. -/
theorem register_refines_exact_custody
    (names : KernelNames) (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (before after : KernelState) (trace : List (Event AdmissionEffects.Operation))
    (current : before.currentPid group.value = some identity)
    (execution : Executes (AdmissionEffects.registerProgram inventory group) trace
      (.registered token next))
    (observations : Observes (AdmissionNativeStep names) before trace after) :
    ∃ descriptor lease,
      next.findToken? token = some ⟨token, group, descriptor, .tentative⟩ ∧
      names.groupOfLease lease = identity ∧ after.pidfds descriptor = some lease ∧
      after.leaseRetired lease = false ∧
      (∀ occupied, before.pidfds occupied ≠ some lease) := by
  obtain ⟨descriptor, registered, exactTrace⟩ :=
    AdmissionEffects.register_success_acquires inventory next group token trace execution
  rw [exactTrace] at observations
  cases observations with
  | cons opened rest =>
    cases rest
    obtain ⟨nativeTrace, nativeExecution, nativeObservations⟩ := opened
    obtain ⟨lease, exactIdentity, binding, active, fresh⟩ :=
      open_refines_exact_identity names before after group.value descriptor identity nativeTrace
        current nativeExecution nativeObservations
    exact ⟨descriptor, lease, inventory.register_exact_entry next group descriptor token registered,
      exactIdentity, binding, active, fresh⟩

/-- ABORT consumes only the exact tentative lease; it grants no group-absence claim. -/
theorem abort_refines_retirement
    (names : KernelNames) (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup) (lease : Nat)
    (before after : KernelState) (trace : List (Event AdmissionEffects.Operation))
    (lookup : inventory.findToken? token = some entry)
    (owned : before.pidfds entry.leaderHandle = some lease)
    (execution : Executes (AdmissionEffects.abortProgram inventory token) trace (.aborted remaining))
    (observations : Observes (AdmissionNativeStep names) before trace after) :
    entry.phase = .tentative ∧ inventory.remove token = .ok (entry, remaining) ∧
      after.leaseRetired lease = true := by
  obtain ⟨actual, selected, phase, removed, exactTrace⟩ :=
    AdmissionEffects.abort_success_retires_tentative inventory remaining token trace execution
  rw [lookup] at selected
  cases Option.some.inj selected
  rw [exactTrace] at observations
  cases observations with
  | cons closed rest =>
    cases rest
    have advance := close_owned names entry.leaderHandle lease before after (.ok ()) owned closed
    exact ⟨phase, removed, advance.retired _ (by simp [KernelState.retire])⟩

private theorem observed_probe_absent
    (names : KernelNames) (before after : KernelState) (entry : BoundProcessGroup)
    (lease : Nat) (owned : before.pidfds entry.leaderHandle = some lease)
    (reaped : before.rootReaped (names.groupOfLease lease) = true)
    (observation : GroupNativeStep names before (.probe entry) (.ok false) after) :
    after.pidfds entry.leaderHandle = some lease ∧
    after.rootReaped (names.groupOfLease lease) = true ∧
    after.groupAlive (names.groupOfLease lease) = false := by
  obtain ⟨nativeTrace, execution, observed⟩ := observation
  obtain ⟨polled, _, trace⟩ := PidfdEffects.probe_false_exact _ _ execution
  rw [trace] at observed
  cases observed with
  | cons poll rest =>
    simp only [PidfdNativeStep] at poll
    have owned := (poll.retained _ (by simp)).trans owned
    have reaped := poll.reaped _ reaped
    cases rest with
    | cons native rest =>
      cases rest
      simp only [PidfdNativeStep, and_self, ite_true] at native
      obtain ⟨actual, binding, absent, advance⟩ := native
      rw [owned] at binding
      cases Option.some.inj binding
      exact ⟨(advance.retained _ (by simp)).trans owned,
        advance.reaped _ reaped, advance.absent _ reaped absent⟩

/--
The production RELEASE tree consumes the exact retained pidfd lease and
establishes stable group absence. Root reaping is essential, not a fairness
assumption: a live leader can otherwise recreate its formerly empty group.
-/
theorem release_refines_retirement
    (names : KernelNames) (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup) (lease : Nat)
    (before after : KernelState) (trace : List (Event GroupEffects.Operation))
    (lookup : inventory.findToken? token = some entry)
    (owned : before.pidfds entry.leaderHandle = some lease)
    (reaped : before.rootReaped (names.groupOfLease lease) = true)
    (execution : Executes (GroupEffects.releaseProgram inventory token) trace (.released remaining))
    (observations : Observes (GroupNativeStep names) before trace after) :
    entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, remaining) ∧
      after.rootReaped (names.groupOfLease lease) = true ∧
      after.groupAlive (names.groupOfLease lease) = false ∧ after.leaseRetired lease = true := by
  obtain ⟨actual, selected, phase, removed, exactTrace⟩ :=
    GroupEffects.release_success_settles_exact_entry inventory remaining token trace execution
  rw [lookup] at selected
  cases Option.some.inj selected
  rw [exactTrace] at observations
  cases observations with
  | cons probe rest =>
    obtain ⟨retained, root, absent⟩ := observed_probe_absent names _ _ entry lease owned reaped probe
    cases rest with
    | cons closed rest =>
      cases rest
      have advance := close_owned names entry.leaderHandle lease _ after (.ok ()) retained closed
      exact ⟨phase, removed, advance.reaped _ root, advance.absent _ root absent,
        advance.retired _ (by simp [KernelState.retire])⟩

/-- Expansion of individual custody operations to their actual native subprograms. -/
def CustodyNativeStep (names : KernelNames) :
    {α : Type} → KernelState → CustodyEffects.Operation daemonPid α → α → KernelState → Prop
  | _, before, .register inventory group, result, after => ∃ nativeTrace,
      Executes (AdmissionEffects.registerProgram inventory group) nativeTrace result.val ∧
      Observes (AdmissionNativeStep names) before nativeTrace after
  | _, before, .abort inventory token, result, after => ∃ nativeTrace,
      Executes (AdmissionEffects.abortProgram inventory token) nativeTrace result.val ∧
      Observes (AdmissionNativeStep names) before nativeTrace after
  | _, before, .signal inventory token signal, result, after => ∃ nativeTrace,
      Executes (GroupEffects.signalProgram inventory token signal) nativeTrace result.val ∧
      Observes (GroupNativeStep names) before nativeTrace after
  | _, before, .release inventory token, result, after => ∃ nativeTrace,
      Executes (GroupEffects.releaseProgram inventory token) nativeTrace result.val ∧
      Observes (GroupNativeStep names) before nativeTrace after
  | _, before, .send _ _, _, after => KernelAdvance [] before after

/-- The actual supervisor cannot attempt OK0 until its exact kernel lease is retired. -/
theorem release_response_refines_retirement
    (names : KernelNames) (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup) (lease : Nat)
    (before after : KernelState) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (lookup : inventory.findToken? token = some entry)
    (owned : before.pidfds entry.leaderHandle = some lease)
    (reaped : before.rootReaped (names.groupOfLease lease) = true)
    (invocation : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
      (CustodyEffects.program descriptor inventory (.release token)) trace)
    (observations : Observes (CustodyNativeStep names) before trace after) :
    ∃ remaining, entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, remaining) ∧
      after.rootReaped (names.groupOfLease lease) = true ∧
      after.groupAlive (names.groupOfLease lease) = false ∧ after.leaseRetired lease = true := by
  obtain ⟨result, remaining, returned, exactTrace⟩ :=
    CustodyEffects.release_send_exact descriptor inventory token trace invocation
  rw [exactTrace] at observations
  cases observations with
  | cons released rest =>
    cases rest
    obtain ⟨nativeTrace, execution, nativeObservations⟩ := released
    rw [returned] at execution
    exact ⟨remaining, release_refines_retirement names inventory remaining token entry lease
      before after nativeTrace lookup owned reaped execution nativeObservations⟩

/--
Linux syscall refinements for the raw pidfd calls and validated one-shot close.
The `close` field includes the descriptor-range guard; callers supply retained
valid kernel descriptors. No field assumes REGISTER, SIGNAL, or RELEASE safety.
-/
structure NativeBoundary (names : KernelNames) (semantics : MonadSemantics IO KernelState) : Prop where
  raw : ∀ {α} {operation : PidfdEffects.Operation α} {before after result},
    semantics.execute (PidfdEffects.invoke operation) before result after →
      PidfdNativeStep names before operation result after
  close : ∀ {descriptor before after result},
    semantics.execute (Posix.close descriptor) before result after →
      PidfdNativeStep names before (.close descriptor) result after

theorem group_invoke_refines (names : KernelNames) (semantics : MonadSemantics IO KernelState)
    (boundary : NativeBoundary names semantics) {α} (operation : GroupEffects.Operation α)
    (before after : KernelState) (result : α)
    (execution : semantics.execute (GroupEffects.invoke operation) before result after) :
    GroupNativeStep names before operation result after := by
  cases operation with
  | signal entry signal =>
      exact Program.interpretValue_refines semantics (PidfdNativeStep names) PidfdEffects.invoke
        boundary.raw _ before after result execution
  | probe entry =>
      exact Program.interpretValue_refines semantics (PidfdNativeStep names) PidfdEffects.invoke
        boundary.raw _ before after result execution
  | close entry => exact boundary.close execution

theorem admission_invoke_refines (names : KernelNames) (semantics : MonadSemantics IO KernelState)
    (boundary : NativeBoundary names semantics) {α} (operation : AdmissionEffects.Operation α)
    (before after : KernelState) (result : α)
    (execution : semantics.execute (AdmissionEffects.invoke operation) before result after) :
    AdmissionNativeStep names before operation result after := by
  cases operation with
  | «open» group =>
      exact Program.interpretValue_refines semantics (PidfdNativeStep names) PidfdEffects.invoke
        boundary.raw _ before after result execution
  | close descriptor => exact boundary.close execution

/-- REGISTER's actual interpreter action establishes fresh, exact tentative kernel custody. -/
theorem register_io_refines_exact_custody
    (names : KernelNames) (semantics : MonadSemantics IO KernelState)
    (boundary : NativeBoundary names semantics) (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (before after : KernelState)
    (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (current : before.currentPid group.value = some identity)
    (outcome : returned.val = .registered token next)
    (execution : semantics.execute
      ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before returned after) :
    ∃ descriptor lease, next.findToken? token = some ⟨token, group, descriptor, .tentative⟩ ∧
      names.groupOfLease lease = identity ∧ after.pidfds descriptor = some lease ∧
      after.leaseRetired lease = false ∧ (∀ occupied, before.pidfds occupied ≠ some lease) := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (AdmissionNativeStep names)
    AdmissionEffects.invoke (fun {_} {_} {_} {_} {_} executed =>
      admission_invoke_refines names semantics boundary _ _ _ _ executed)
    _ before after returned execution
  rw [outcome] at followed
  exact register_refines_exact_custody names inventory next group token identity before after trace
    current followed observed

/-- RELEASE's actual IO action retires the exact retained lease after root reaping. -/
theorem release_io_refines_retirement
    (names : KernelNames) (semantics : MonadSemantics IO KernelState)
    (boundary : NativeBoundary names semantics) (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup) (lease : Nat)
    (before after : KernelState)
    (returned : CustodyEffects.Checked (GroupEffects.releaseProgram inventory token))
    (lookup : inventory.findToken? token = some entry)
    (owned : before.pidfds entry.leaderHandle = some lease)
    (reaped : before.rootReaped (names.groupOfLease lease) = true)
    (outcome : returned.val = .released remaining)
    (execution : semantics.execute
      ((GroupEffects.releaseProgram inventory token).interpret GroupEffects.invoke)
      before returned after) :
    entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, remaining) ∧
      after.rootReaped (names.groupOfLease lease) = true ∧
      after.groupAlive (names.groupOfLease lease) = false ∧ after.leaseRetired lease = true := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (GroupNativeStep names)
    GroupEffects.invoke (fun {_} {_} {_} {_} {_} executed =>
      group_invoke_refines names semantics boundary _ _ _ _ executed)
    _ before after returned execution
  rw [outcome] at followed
  exact release_refines_retirement names inventory remaining token entry lease before after trace
    lookup owned reaped followed observed

structure ProjectedNativeBoundary (names : KernelNames) (semantics : MonadSemantics IO world)
    (kernel : world → KernelState) : Prop where
  raw : ∀ {α} {operation : PidfdEffects.Operation α} {before after result},
    semantics.execute (PidfdEffects.invoke operation) before result after →
      PidfdNativeStep names (kernel before) operation result (kernel after)
  close : ∀ {descriptor before after result},
    semantics.execute (Posix.close descriptor) before result after →
      PidfdNativeStep names (kernel before) (.close descriptor) result (kernel after)

private theorem project_observations {Op : Type → Type} (view : world → state)
    (native : ∀ {α}, state → Op α → α → state → Prop)
    (before after : world) (trace : List (Event Op))
    (observed : Observes (fun first operation result last =>
      native (view first) operation result (view last)) before trace after) :
    Observes native (view before) trace (view after) := by
  induction observed with
  | nil => exact .nil
  | cons step rest ih => exact .cons step ih

private theorem interpreted_projection {Op : Type → Type} {α : Type}
    (semantics : MonadSemantics IO world) (view : world → state)
    (native : ∀ {α}, state → Op α → α → state → Prop) (invoke : ∀ {α}, Op α → IO α)
    (leaf : ∀ {α} {operation : Op α} {before after result},
      semantics.execute (invoke operation) before result after → native (view before) operation result (view after))
    (program : Program Op α) (before after : world) (returned : CustodyEffects.Checked program)
    (execution : semantics.execute (program.interpret invoke) before returned after) :
    ∃ trace, Executes program trace returned.val ∧ Observes native (view before) trace (view after) := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics
    (fun first operation result last => native (view first) operation result (view last))
    invoke leaf program before after returned execution
  exact ⟨trace, followed, project_observations view native before after trace observed⟩

private theorem interpreted_value_projection {Op : Type → Type} {α : Type}
    (semantics : MonadSemantics IO world) (view : world → state)
    (native : ∀ {α}, state → Op α → α → state → Prop) (invoke : ∀ {α}, Op α → IO α)
    (leaf : ∀ {α} {operation : Op α} {before after result},
      semantics.execute (invoke operation) before result after → native (view before) operation result (view after))
    (program : Program Op α) (before after : world) (returned : α)
    (execution : semantics.execute (do pure (← program.interpret invoke).val) before returned after) :
    ∃ trace, Executes program trace returned ∧ Observes native (view before) trace (view after) := by
  obtain ⟨trace, followed, observed⟩ := Program.interpretValue_refines semantics
    (fun first operation result last => native (view first) operation result (view last))
    invoke leaf program before after returned execution
  exact ⟨trace, followed, project_observations view native before after trace observed⟩

theorem group_invoke_projected (names : KernelNames) (semantics : MonadSemantics IO world)
    (kernel : world → KernelState) (boundary : ProjectedNativeBoundary names semantics kernel)
    {α} (operation : GroupEffects.Operation α) (before after : world) (result : α)
    (execution : semantics.execute (GroupEffects.invoke operation) before result after) :
    GroupNativeStep names (kernel before) operation result (kernel after) := by
  cases operation with
  | signal entry signal =>
    exact interpreted_value_projection semantics kernel (PidfdNativeStep names) PidfdEffects.invoke
      boundary.raw _ before after result execution
  | probe entry =>
    exact interpreted_value_projection semantics kernel (PidfdNativeStep names) PidfdEffects.invoke
      boundary.raw _ before after result execution
  | close entry => exact boundary.close execution

theorem admission_invoke_projected (names : KernelNames) (semantics : MonadSemantics IO world)
    (kernel : world → KernelState) (boundary : ProjectedNativeBoundary names semantics kernel)
    {α} (operation : AdmissionEffects.Operation α) (before after : world) (result : α)
    (execution : semantics.execute (AdmissionEffects.invoke operation) before result after) :
    AdmissionNativeStep names (kernel before) operation result (kernel after) := by
  cases operation with
  | «open» group =>
    exact interpreted_value_projection semantics kernel (PidfdNativeStep names) PidfdEffects.invoke
      boundary.raw _ before after result execution
  | close descriptor => exact boundary.close execution

theorem release_response_io_refines_retirement (names : KernelNames)
    (semantics : MonadSemantics IO world) (kernel : world → KernelState)
    (boundary : ProjectedNativeBoundary names semantics kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (entry : BoundProcessGroup) (lease : Nat)
    (before after : world) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (lookup : inventory.findToken? token = some entry)
    (owned : (kernel before).pidfds entry.leaderHandle = some lease)
    (reaped : (kernel before).rootReaped (names.groupOfLease lease) = true)
    (invocation : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
      (CustodyEffects.program descriptor inventory (.release token)) trace)
    (observed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
      semantics.execute (CustodyEffects.invoke operation) first result last) before trace after) :
    ∃ remaining, entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, remaining) ∧
      (kernel after).rootReaped (names.groupOfLease lease) = true ∧
      (kernel after).groupAlive (names.groupOfLease lease) = false ∧ (kernel after).leaseRetired lease = true := by
  obtain ⟨result, remaining, value, traceEq⟩ := CustodyEffects.release_send_exact descriptor inventory token trace invocation
  rw [traceEq] at observed
  cases observed with
  | cons released rest =>
    cases rest
    obtain ⟨nativeTrace, followed, native⟩ := interpreted_projection semantics kernel (GroupNativeStep names)
      GroupEffects.invoke (group_invoke_projected names semantics kernel boundary _ _ _ _) _ before after result released
    rw [value] at followed
    exact ⟨remaining, release_refines_retirement names inventory remaining token entry lease
      (kernel before) (kernel after) nativeTrace lookup owned reaped followed native⟩

theorem register_response_io_refines_custody (names : KernelNames)
    (semantics : MonadSemantics IO world) (kernel : world → KernelState)
    (boundary : ProjectedNativeBoundary names semantics kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId)
    (token : RegistrationToken) (identity : Nat) (before after : world)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (current : (kernel before).currentPid group.value = some identity)
    (invocation : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.registered token))
      (CustodyEffects.program descriptor inventory (.register group)) trace)
    (observed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
      semantics.execute (CustodyEffects.invoke operation) first result last) before trace after) :
    ∃ (next : RegistrationInventory daemonPid) (descriptor : Fd) (lease : Nat),
      next.findToken? token = some ⟨token, group, descriptor, .tentative⟩ ∧
      names.groupOfLease lease = identity ∧ (kernel after).pidfds descriptor = some lease ∧
      (kernel after).leaseRetired lease = false ∧ (∀ occupied, (kernel before).pidfds occupied ≠ some lease) := by
  obtain ⟨result, next, value, traceEq⟩ := CustodyEffects.register_send_exact descriptor inventory group token trace invocation
  rw [traceEq] at observed
  cases observed with
  | cons registered rest =>
    cases rest
    obtain ⟨nativeTrace, followed, native⟩ := interpreted_projection semantics kernel (AdmissionNativeStep names)
      AdmissionEffects.invoke (admission_invoke_projected names semantics kernel boundary _ _ _ _) _ before after result registered
    rw [value] at followed
    exact ⟨next, register_refines_exact_custody names inventory next group token identity
      (kernel before) (kernel after) nativeTrace current followed native⟩

theorem abort_response_io_refines_retirement (names : KernelNames)
    (semantics : MonadSemantics IO world) (kernel : world → KernelState)
    (boundary : ProjectedNativeBoundary names semantics kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (entry : BoundProcessGroup) (lease : Nat) (before after : world)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (lookup : inventory.findToken? token = some entry)
    (owned : (kernel before).pidfds entry.leaderHandle = some lease)
    (invocation : InvokesWhere (CustodyEffects.Operation.Sends descriptor .ok)
      (CustodyEffects.program descriptor inventory (.abort token)) trace)
    (observed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
      semantics.execute (CustodyEffects.invoke operation) first result last) before trace after) :
    ∃ next, entry.phase = .tentative ∧ inventory.remove token = .ok (entry, next) ∧
      (kernel after).leaseRetired lease = true := by
  obtain ⟨result, next, value, traceEq⟩ := CustodyEffects.abort_send_exact descriptor inventory token trace invocation
  rw [traceEq] at observed
  cases observed with
  | cons aborted rest =>
    cases rest
    obtain ⟨nativeTrace, followed, native⟩ := interpreted_projection semantics kernel (AdmissionNativeStep names)
      AdmissionEffects.invoke (admission_invoke_projected names semantics kernel boundary _ _ _ _) _ before after result aborted
    rw [value] at followed
    exact ⟨next, abort_refines_retirement names inventory next token entry lease
      (kernel before) (kernel after) nativeTrace lookup owned followed native⟩

end Process.Ownership
