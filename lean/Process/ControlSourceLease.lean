module

public import Process.ControlLease
public import Process.ControlObservation
import all Process.ControlLease
import all Process.ControlRetention
import all Process.RegistryLease
import all Process.RegistrySource
import all Process.SupervisorSource
import all ProcessGuard.GroupEffects
import all ProcessGuard.CustodyEffects

public section

namespace Process.ControlSourceLease

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention Process.RegistryLease

theorem input_history_source (io : MonadSemantics IO world) (descriptor : Fd)
    (quiet : world → world → Prop) (initial current : ControlEffects.Receive.State daemonPid)
    (before after : world)
    (source : ∀ first last, quiet first last → SupervisorSource.Ambient io first last)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial before current after) :
    ChannelEpoch.InputHistory io descriptor (SupervisorSource.Ambient io) initial before current after := by
  induction history with
  | initial => exact .initial
  | consumed returned previous ran success ih => exact .consumed returned ih ran success
  | ambient previous activity ih => exact .ambient ih (source _ _ activity)

theorem dispatch_preserves_original_leases
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : ControlRetention.NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (descriptor : Fd) (initial : ControlEffects.Receive.State daemonPid) (before : world)
    (dispatch : ControlObservation.RequestDispatch io descriptor initial before)
    (source : ∀ first last, dispatch.quiet first last → SupervisorSource.Ambient io first last)
    (owned : InventoryOwnership initial.control.registrations (kernel before)) :
    RegistrySource.Forward initial.control.registrations dispatch.current.registrations ∧
      InventoryOwnership dispatch.current.registrations (kernel dispatch.dispatchAt) ∧
      Retains initial.control.registrations dispatch.current.registrations
        (kernel before) (kernel dispatch.dispatchAt) := by
  have history := input_history_source io descriptor dispatch.quiet initial dispatch.state before dispatch.before
    source dispatch.history
  have currentOwned := ControlRetention.input_history_preserves_inventory base io lifted runtime errors names kernel
    native frames writes control directories stderr ambient descriptor _ _ _ _ owned history
  have retained := ControlLease.input_history_retains base io lifted runtime errors names kernel native frames writes
    control directories stderr ambient descriptor _ _ _ _ owned history
  have forward := RegistrySource.input_history_advances_inventory io descriptor _ _ _ _ _ history
  obtain ⟨_, _, bytes, nonempty, sameFrames, exactTrace⟩ :=
    ControlEffects.Receive.frames_invocation_source descriptor descriptor dispatch.state dispatch.state.control
      dispatch.frames dispatch.receiveTrace dispatch.receiving
  have read : io.execute (Posix.read descriptor
      (UInt32.ofNat (controlBufferSize - dispatch.state.framer.pendingSize)))
      dispatch.before (.ok bytes) dispatch.readAt := by
    have observed := dispatch.received
    rw [exactTrace] at observed
    cases observed with
    | cons read remaining => cases remaining; exact read
  have readFrame := ControlRetention.read_preserves io kernel control _ _ _ _ _ read
  have readOwned := currentOwned.frame _ _ _ readFrame
  have readRetains : Retains initial.control.registrations dispatch.state.control.registrations
      (kernel before) (kernel dispatch.readAt) := by
    intro token original current lease registered present live
    exact readFrame _ _ (by simp) (retained token original current lease registered present live)
  obtain ⟨restForward, finalOwned, restRetains⟩ := ControlLease.frames_invocation_retains io runtime names kernel
    native frames writes control descriptor dispatch.frames (0, dispatch.state.control)
    (.dispatch descriptor dispatch.current dispatch.selected) dispatch.frameTrace dispatch.readAt dispatch.dispatchAt
    readOwned dispatch.selecting dispatch.framed
  exact ⟨.trans forward restForward, finalOwned,
    Retains.trans _ _ _ _ _ _ forward restForward readRetains restRetains⟩

def IsSignal : {α : Type} → CustodyEffects.Operation daemonPid α → Prop
  | _, .signal _ _ _ => True
  | _, _ => False

private theorem respond_ne_signal (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response : Response)
    (trace : List (Event (CustodyEffects.Operation daemonPid))) :
    ¬ InvokesWhere IsSignal (CustodyEffects.respond descriptor inventory response) trace := by
  intro invoked
  cases invoked with
  | here impossible => cases impossible
  | step remaining => cases remaining

theorem custody_signal_invocation_source (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (kind : ManagedSignal)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (invoked : InvokesWhere IsSignal
      (CustodyEffects.program descriptor inventory (.signal token kind)) trace) : trace = [] := by
  cases invoked with
  | here => rfl
  | step remaining =>
    dsimp only at remaining
    split at remaining
    · exact False.elim (respond_ne_signal descriptor inventory .ok _ remaining)
    · exact False.elim (respond_ne_signal descriptor inventory _ _ remaining)

/-- Native signal progress reached through the current custody dispatch. -/
structure SignalAttempt (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (kind : ManagedSignal) (before after : world) where
  source : partialIO.progress
    ((CustodyEffects.program descriptor inventory (.signal token kind)).interpret CustodyEffects.invoke) before after
  entry : BoundProcessGroup
  actualKind : ManagedSignal
  groupAt : world
  signalAt : world
  custodyTrace : List (Event (CustodyEffects.Operation daemonPid))
  custodyInvocation : InvokesWhere IsSignal
    (CustodyEffects.program descriptor inventory (.signal token kind)) custodyTrace
  custodyObserved : Observes (fun first operation result last =>
    io.execute (CustodyEffects.invoke operation) first result last) before custodyTrace groupAt
  groupTrace : List (Event GroupEffects.Operation)
  groupInvocation : Invokes (GroupEffects.signalProgram inventory token kind) groupTrace (.signal entry actualKind)
  groupObserved : Observes (fun first operation result last =>
    io.execute (GroupEffects.invoke operation) first result last) groupAt groupTrace signalAt
  native : partialIO.progress (GroupEffects.invoke (.signal entry actualKind)) signalAt after

private theorem nil_observed {Op : Type → Type} {world : Type}
    {step : ∀ {α}, world → Op α → α → world → Prop} {before after : world}
    (observed : Observes step before [] after) : after = before := by
  cases observed
  rfl

theorem signal_dispatch_uses_original_lease
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : ControlRetention.NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (descriptor : Fd) (initial : ControlEffects.Receive.State daemonPid) (before : world)
    (dispatch : ControlObservation.RequestDispatch io descriptor initial before)
    (source : ∀ first last, dispatch.quiet first last → SupervisorSource.Ambient io first last)
    (owned : InventoryOwnership initial.control.registrations (kernel before))
    (token : RegistrationToken) (kind : ManagedSignal) (original : BoundProcessGroup) (lease : Nat)
    (registered : initial.control.registrations.findToken? token = some original)
    (live : LiveLease (kernel before) original.leaderHandle lease)
    (command : dispatch.command = .signal token kind) (after : world)
    (attempt : SignalAttempt io partialIO descriptor dispatch.current.registrations token kind dispatch.dispatchAt after) :
    attempt.entry.phase = .confirmed ∧ attempt.actualKind = kind ∧
      RegistrySource.SameIdentity original attempt.entry ∧
      LiveLease (kernel attempt.signalAt) attempt.entry.leaderHandle lease ∧
      attempt.signalAt = dispatch.dispatchAt ∧
      partialIO.progress (Posix.signalPidfdGroup original.leaderHandle
        (match (generalizing := false) kind with | .term => .term | .kill => .kill)) dispatch.dispatchAt after := by
  obtain ⟨forward, _, retained⟩ := dispatch_preserves_original_leases base io lifted runtime errors names kernel
    native frames writes control directories stderr ambient descriptor initial before dispatch source owned
  obtain ⟨phase, sameKind, identity, originalLive, empty⟩ := RegistryLease.signal_uses_retained_identity
    initial.control.registrations dispatch.current.registrations (kernel before) (kernel dispatch.dispatchAt)
    forward retained token original attempt.entry lease registered live kind attempt.actualKind
    attempt.groupTrace attempt.groupInvocation
  have custodyEmpty := custody_signal_invocation_source descriptor dispatch.current.registrations token kind
    attempt.custodyTrace attempt.custodyInvocation
  have groupAt : attempt.groupAt = dispatch.dispatchAt := by
    have observed := attempt.custodyObserved
    rw [custodyEmpty] at observed
    exact nil_observed observed
  have signalAt : attempt.signalAt = dispatch.dispatchAt := by
    have observed := attempt.groupObserved
    rw [empty] at observed
    exact (nil_observed observed).trans groupAt
  refine ⟨phase, sameKind, identity, signalAt.symm ▸ originalLive, signalAt, ?_⟩
  have progressed := attempt.native
  cases kind <;> simpa only [GroupEffects.invoke, sameKind, signalAt, identity.2.2] using progressed

end Process.ControlSourceLease
