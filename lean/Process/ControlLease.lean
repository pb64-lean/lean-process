module

public import Process.ControlRetention
public import Process.RegistryLease
import all Process.ControlRetention
import all Process.RegistryLease
import all Process.RegistryRetention
import all Process.RegistrySource
import all Process.SupervisorSource
import all ProcessGuard.Supervisor
import all ProcessGuard.ControlEffects
import all ProcessGuard.Posix

public section

namespace Process.ControlLease

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention
open Process.RegistryLease Process.ControlRetention

section

variable {world : Type} (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
  (names : KernelNames) (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
  (frames : NativeFrames io kernel) (writes : WriteFrames io kernel) (control : ControlRetention.NativeBoundary io kernel)

include runtime writes in
private theorem respond_preserves (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (executed : Executes (ControlEffects.respond descriptor state response) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    Retains state.registrations (RegistrySource.controlInventory outcome) (kernel before) (kernel after) := by
  cases executed with
  | call finished =>
    obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
    cases observed with
    | cons sent rest =>
      cases rest
      have frame : RetainsExcept [] (kernel before) (kernel after) := by
        intro held lease allowed live
        exact send_io_preserves_existing_lease io runtime kernel writes descriptor response held lease
          _ _ _ live sent
      split <;> exact .of_frame _ _ _ _ frame

include runtime native frames writes control

private theorem request_preserves (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (request : Request) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : Executes (ControlEffects.request descriptor state request) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    Retains state.registrations (RegistrySource.controlInventory outcome) (kernel before) (kernel after) := by
  cases request
  case ping =>
    cases executed with
    | call finished =>
      cases observed with
      | cons read rest =>
        have prior := clock_preserves io kernel control _ _ _ read
        dsimp only at finished
        split at finished
        · cases finished; cases rest; exact .of_frame _ _ _ _ prior
        · split at finished
          · cases finished; cases rest; exact .of_frame _ _ _ _ prior
          · cases finished with
            | call finished =>
              obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
              cases rest with
              | cons sent rest =>
                cases rest
                rename_i checkedAt clockResult now heartbeatResult heartbeat renewal sentResult
                have retained : RetainsExcept [] (kernel checkedAt) (kernel after) := by
                  intro held lease allowed live
                  exact send_io_preserves_existing_lease io runtime kernel writes descriptor .ok held lease
                    _ _ _ live sent
                have final : RetainsExcept [] (kernel before) (kernel after) := by
                  intro held lease allowed live
                  exact retained held lease allowed (prior held lease allowed live)
                split <;> exact .of_frame _ _ _ _ final
  all_goals
    cases executed with
    | call finished =>
      obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
      cases observed with
      | cons custody rest =>
        cases rest
        have nextOwned := RegistryLease.custody_io_retains io runtime names kernel native frames writes
          _ _ _ _ _ _ owned custody
        split
        all_goals simp only [RegistrySource.controlInventory, RegistrySource.outcomeInventory, *] at * <;> assumption

theorem frame_retains (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : Executes (ControlEffects.frame descriptor state bytes) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    Retains state.registrations (RegistrySource.controlInventory outcome) (kernel before) (kernel after) := by
  unfold ControlEffects.frame at executed
  split at executed
  · exact respond_preserves io runtime kernel writes _ _ _ _ _ _ _ executed observed
  · exact request_preserves io runtime names kernel native frames writes control _ _ _ _ _ _ _ owned executed observed

theorem frame_io_retains (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : io.execute (ControlEffects.run descriptor state bytes) before returned after) :
    Retains state.registrations (RegistrySource.controlInventory returned.val) (kernel before) (kernel after) := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.frame_run_has_native_history io descriptor state bytes
    before after returned executed
  exact frame_retains io runtime names kernel native frames writes control
    descriptor state bytes trace returned.val before after owned followed observed

private theorem frames_step_retains (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (result : Sum (ControlEffects.Outcome daemonPid) (Nat × ControlEffects.State daemonPid))
    (before after : world) (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : Executes ((ControlEffects.Frames.machine descriptor input).step initial) trace result)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation)
      first result last) before trace after) :
    Retains initial.2.registrations (framesInventory result) (kernel before) (kernel after) := by
  simp only [ControlEffects.Frames.machine] at executed
  split at executed
  · cases executed; cases observed; exact .refl _ _
  · cases executed with
    | call finished =>
      obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
      cases observed with
      | cons ran rest =>
        cases rest
        have nextOwned := frame_io_retains io runtime names kernel native frames writes control
          _ _ _ _ _ _ owned ran
        split
        all_goals simp only [framesInventory, RegistrySource.controlInventory, *] at * <;> assumption

theorem frames_retain (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : (ControlEffects.Frames.machine descriptor input).Executes initial trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation)
      first result last) before trace after) :
    Retains initial.2.registrations (RegistrySource.controlInventory outcome) (kernel before) (kernel after) := by
  induction executed generalizing before after with
  | done finished =>
    exact frames_step_retains io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished observed
  | next finished remaining ih =>
    obtain ⟨middle, first, rest⟩ := observed.split
    have middleOwned := ControlRetention.frames_step_preserves io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished first
    have firstForward := RegistrySource.frames_step_advances _ _ _ _ _ finished
    have restForward := RegistrySource.frames_advance_inventory _ _ _ _ _ remaining
    exact Retains.trans _ _ _ _ _ _ firstForward restForward
      (frames_step_retains io runtime names kernel native frames writes control _ _ _ _ _ _ _ owned finished first)
      (ih _ _ middleOwned rest)

theorem frames_io_retain (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid) (before after : world)
    (returned : {value // ∃ trace, (ControlEffects.Frames.machine descriptor input).Executes initial trace value})
    (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : io.execute (ControlEffects.Frames.run descriptor initial.2 input initial.1)
      before returned after) :
    Retains initial.2.registrations (RegistrySource.controlInventory returned.val) (kernel before) (kernel after) := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last)
    _ ControlEffects.Frames.invoke (fun ran => ran) initial before after returned executed
  exact frames_retain io runtime names kernel native frames writes control
    descriptor input initial trace returned.val before after owned followed observed

theorem receive_io_retains (descriptor : Fd) (initial next : ControlEffects.Receive.State daemonPid)
    (before after : world) (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor initial))
    (owned : InventoryOwnership initial.control.registrations (kernel before))
    (executed : io.execute (ControlEffects.Receive.run descriptor initial) before returned after)
    (success : returned.val = .consumed next) :
    Retains initial.control.registrations next.control.registrations (kernel before) (kernel after) := by
  rcases ChannelEpoch.receive_io_framing io descriptor initial next before after returned success executed with
    ⟨rfl, read⟩ | ⟨bytes, readAt, handled, nonempty, valid, framer, continued, read, ran⟩
  · exact .of_frame _ _ _ _ (read_preserves io kernel control _ _ _ _ _ read)
  · have readFrame := read_preserves io kernel control _ _ _ _ _ read
    have prior := owned.frame _ _ _ readFrame
    have final := frames_io_retain io runtime names kernel native frames writes control
      descriptor _ (0, initial.control) readAt after handled prior ran
    simp only [continued, RegistrySource.controlInventory] at final
    intro token original current lease registered present live
    exact final token original current lease registered present (readFrame _ _ (by simp) live)

omit runtime native frames writes control in
def FrameOwnership (initial : RegistrationInventory daemonPid) (before after : KernelState) :
    {α : Type} → ControlEffects.Frames.Operation daemonPid α → Prop
  | _, .dispatch _ current _ => RegistrySource.Forward initial current.registrations ∧
      InventoryOwnership current.registrations after ∧ Retains initial current.registrations before after

omit runtime native frames writes control in
theorem FrameOwnership.prepend (initial middle : RegistrationInventory daemonPid)
    (before between after : KernelState) {α : Type} (operation : ControlEffects.Frames.Operation daemonPid α)
    (forward : RegistrySource.Forward initial middle) (retained : Retains initial middle before between)
    (remaining : FrameOwnership middle between after operation) : FrameOwnership initial before after operation := by
  cases operation with
  | dispatch descriptor current bytes =>
    obtain ⟨restForward, currentOwned, restRetains⟩ := remaining
    exact ⟨.trans forward restForward, currentOwned,
      Retains.trans _ _ _ _ _ _ forward restForward retained restRetains⟩

theorem frames_invocation_retains (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid) {α : Type} (operation : ControlEffects.Frames.Operation daemonPid α)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid))) (before after : world)
    (owned : InventoryOwnership initial.2.registrations (kernel before))
    (invoked : (ControlEffects.Frames.machine descriptor input).Invokes initial trace operation)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation)
      first result last) before trace after) :
    FrameOwnership initial.2.registrations (kernel before) (kernel after) operation := by
  induction invoked generalizing before after with
  | here called =>
    simp only [ControlEffects.Frames.machine] at called
    split at called
    · cases called
    · cases called with
      | here => cases observed; exact ⟨.same, owned, .refl _ _⟩
      | step remaining => cases remaining
  | next finished remaining ih =>
    obtain ⟨middle, first, rest⟩ := observed.split
    have middleOwned := ControlRetention.frames_step_preserves io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished first
    have firstForward := RegistrySource.frames_step_advances _ _ _ _ _ finished
    have firstRetains := frames_step_retains io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished first
    exact FrameOwnership.prepend _ _ _ _ _ _ firstForward firstRetains (ih _ _ middleOwned rest)

end

theorem input_history_retains
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : ControlRetention.NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (descriptor : Fd) (initial next : ControlEffects.Receive.State daemonPid) (before after : world)
    (owned : InventoryOwnership initial.control.registrations (kernel before))
    (history : ChannelEpoch.InputHistory io descriptor (SupervisorSource.Ambient io) initial before next after) :
    Retains initial.control.registrations next.control.registrations (kernel before) (kernel after) := by
  induction history with
  | initial => exact .refl _ _
  | consumed returned previous ran success ih =>
    have middleOwned := ControlRetention.input_history_preserves_inventory base io lifted runtime errors names kernel
      native frames writes control directories stderr ambient descriptor _ _ _ _ owned previous
    have firstForward := RegistrySource.input_history_advances_inventory io descriptor _ _ _ _ _ previous
    obtain ⟨trace, followed⟩ := returned.property
    rw [success] at followed
    have restForward := RegistrySource.receive_advances descriptor _ _ trace followed
    exact Retains.trans _ _ _ _ _ _ firstForward restForward ih
      (receive_io_retains io runtime names kernel native frames writes control descriptor _ _ _ _ returned middleOwned ran success)
  | ambient previous activity ih =>
    have retained := SupervisorRetention.ambient_retains_existing_pidfds base io errors kernel directories stderr
      ambient lifted runtime _ _ activity
    intro token original current lease registered present live
    exact retained _ _ (by simp) (ih token original current lease registered present live)

theorem loop_invocation_retains
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : ControlRetention.NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (initial current : SupervisorState) (before after : world) (trace : List (Event SuperviseOperation))
    (owned : InventoryOwnership initial.registrations (kernel before))
    (invoked : superviseMachine.Invokes initial trace (.step current))
    (observed : Observes (fun first operation result last => io.execute (superviseInvoke operation)
      first result last) before trace after)
    (token : RegistrationToken) (original retained : BoundProcessGroup) (lease : Nat)
    (registered : initial.registrations.findToken? token = some original)
    (present : current.registrations.findToken? token = some retained)
    (live : LiveLease (kernel before) original.leaderHandle lease) :
    RegistrySource.SameIdentity original retained ∧ LiveLease (kernel after) retained.leaderHandle lease := by
  obtain ⟨next, sameView, history⟩ := SupervisorSource.loop_invocation_has_input_history io initial current
    before after trace invoked observed
  have kept := input_history_retains base io lifted runtime errors names kernel native frames writes control
    directories stderr ambient initial.controlFd _ next before after owned history
  have presentNext : next.control.registrations.findToken? token = some retained := by
    have selected := congrArg (fun view : Σ pid, Fd × ControlEffects.Receive.State pid =>
      view.2.2.control.registrations.findToken? token) sameView
    dsimp only [SupervisorSource.inputView] at selected
    exact selected.symm.trans present
  have identity := SupervisorSource.loop_invocation_retains_registration io initial current before after trace
    invoked observed token original retained registered present
  have final := kept token original retained lease registered presentNext live
  rw [identity.2.2] at final
  exact ⟨identity, final⟩

end Process.ControlLease
