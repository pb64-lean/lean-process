module

public import Process.SupervisorRetention
import all Process.RegistryRetention
import all Process.RegistrySource
import all Process.SupervisorSource
import all ProcessGuard.Supervisor
import all ProcessGuard.ControlEffects
import all ProcessGuard.Posix

public section

namespace Process.ControlRetention

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

structure NativeBoundary (io : MonadSemantics IO world) (kernel : world → KernelState) : Prop where
  clock : ∀ {before after result}, io.execute IO.monoMsNow before result after →
    RetainsExcept [] (kernel before) (kernel after)
  read : ∀ {descriptor count before after result},
    io.execute (Native.readRaw descriptor count) before result after →
      RetainsExcept [] (kernel before) (kernel after)

section

variable {world : Type} (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
  (names : KernelNames) (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
  (frames : NativeFrames io kernel) (writes : WriteFrames io kernel) (control : NativeBoundary io kernel)

include control in
private theorem clock_preserves (before after : world) (result : SysResult UInt64)
    (executed : io.execute Posix.monotonicMilliseconds before result after) :
    RetainsExcept [] (kernel before) (kernel after) := by
  obtain ⟨readAt, read, reading, returned⟩ := io.bind_inv executed
  split at returned
  all_goals cases (io.pure_inv returned).2; exact control.clock reading

include control in
private theorem read_preserves (descriptor : Fd) (count : UInt32) (before after : world)
    (result : SysResult ByteArray) (executed : io.execute (Posix.read descriptor count) before result after) :
    RetainsExcept [] (kernel before) (kernel after) := by
  unfold Posix.read at executed
  split at executed
  · cases (io.pure_inv executed).2
    intro descriptor lease allowed live
    exact live
  · exact control.read executed

include runtime writes in
private theorem respond_preserves (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : Executes (ControlEffects.respond descriptor state response) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    InventoryOwnership (RegistrySource.controlInventory outcome) (kernel after) := by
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
      split <;> exact owned.frame _ _ _ frame

include runtime native frames writes control

private theorem request_preserves (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (request : Request) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : Executes (ControlEffects.request descriptor state request) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    InventoryOwnership (RegistrySource.controlInventory outcome) (kernel after) := by
  cases request
  case ping =>
    cases executed with
    | call finished =>
      cases observed with
      | cons read rest =>
        have prior := owned.frame _ _ _ (clock_preserves io kernel control _ _ _ read)
        dsimp only at finished
        split at finished
        · cases finished; cases rest; exact prior
        · split at finished
          · cases finished; cases rest; exact prior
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
                have final := prior.frame _ _ _ retained
                split <;> exact final
  all_goals
    cases executed with
    | call finished =>
      obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
      cases observed with
      | cons custody rest =>
        cases rest
        have nextOwned := custody_io_preserves_inventory_ownership io runtime names kernel native frames writes
          _ _ _ _ _ _ owned custody
        split
        all_goals simp only [RegistrySource.controlInventory, RegistrySource.outcomeInventory, *] at * <;> assumption

theorem frame_preserves_inventory (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : Executes (ControlEffects.frame descriptor state bytes) trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation)
      first result last) before trace after) :
    InventoryOwnership (RegistrySource.controlInventory outcome) (kernel after) := by
  unfold ControlEffects.frame at executed
  split at executed
  · exact respond_preserves io runtime kernel writes _ _ _ _ _ _ _ owned executed observed
  · exact request_preserves io runtime names kernel native frames writes control _ _ _ _ _ _ _ owned executed observed

theorem frame_io_preserves_inventory (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (owned : InventoryOwnership state.registrations (kernel before))
    (executed : io.execute (ControlEffects.run descriptor state bytes) before returned after) :
    InventoryOwnership (RegistrySource.controlInventory returned.val) (kernel after) := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.frame_run_has_native_history io descriptor state bytes
    before after returned executed
  exact frame_preserves_inventory io runtime names kernel native frames writes control
    descriptor state bytes trace returned.val before after owned followed observed

omit runtime native frames writes control in
def framesInventory : Sum (ControlEffects.Outcome daemonPid) (Nat × ControlEffects.State daemonPid) →
    RegistrationInventory daemonPid
  | .inl outcome => RegistrySource.controlInventory outcome
  | .inr next => next.2.registrations

private theorem frames_step_preserves (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (result : Sum (ControlEffects.Outcome daemonPid) (Nat × ControlEffects.State daemonPid))
    (before after : world) (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : Executes ((ControlEffects.Frames.machine descriptor input).step initial) trace result)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation)
      first result last) before trace after) :
    InventoryOwnership (framesInventory result) (kernel after) := by
  simp only [ControlEffects.Frames.machine] at executed
  split at executed
  · cases executed; cases observed; exact owned
  · cases executed with
    | call finished =>
      obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
      cases observed with
      | cons ran rest =>
        cases rest
        have nextOwned := frame_io_preserves_inventory io runtime names kernel native frames writes control
          _ _ _ _ _ _ owned ran
        split
        all_goals simp only [framesInventory, RegistrySource.controlInventory, *] at * <;> assumption

theorem frames_preserve_inventory (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid) (before after : world)
    (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : (ControlEffects.Frames.machine descriptor input).Executes initial trace outcome)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation)
      first result last) before trace after) :
    InventoryOwnership (RegistrySource.controlInventory outcome) (kernel after) := by
  induction executed generalizing before after with
  | done finished =>
    exact frames_step_preserves io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished observed
  | next finished remaining ih =>
    obtain ⟨middle, first, rest⟩ := observed.split
    exact ih _ _ (frames_step_preserves io runtime names kernel native frames writes control
      _ _ _ _ _ _ _ owned finished first) rest

theorem frames_io_preserve_inventory (descriptor : Fd) (input : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid) (before after : world)
    (returned : {value // ∃ trace, (ControlEffects.Frames.machine descriptor input).Executes initial trace value})
    (owned : InventoryOwnership initial.2.registrations (kernel before))
    (executed : io.execute (ControlEffects.Frames.run descriptor initial.2 input initial.1)
      before returned after) :
    InventoryOwnership (RegistrySource.controlInventory returned.val) (kernel after) := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last)
    _ ControlEffects.Frames.invoke (fun ran => ran) initial before after returned executed
  exact frames_preserve_inventory io runtime names kernel native frames writes control
    descriptor input initial trace returned.val before after owned followed observed

theorem receive_io_preserves_inventory (descriptor : Fd)
    (initial next : ControlEffects.Receive.State daemonPid) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor initial))
    (owned : InventoryOwnership initial.control.registrations (kernel before))
    (executed : io.execute (ControlEffects.Receive.run descriptor initial) before returned after)
    (success : returned.val = .consumed next) :
    InventoryOwnership next.control.registrations (kernel after) := by
  rcases ChannelEpoch.receive_io_framing io descriptor initial next before after returned success executed with
    ⟨rfl, read⟩ | ⟨bytes, readAt, handled, nonempty, valid, framer, continued, read, ran⟩
  · exact owned.frame _ _ _ (read_preserves io kernel control _ _ _ _ _ read)
  · have prior := owned.frame _ _ _ (read_preserves io kernel control _ _ _ _ _ read)
    have final := frames_io_preserve_inventory io runtime names kernel native frames writes control
      descriptor _ (0, initial.control) readAt after handled prior ran
    simpa only [continued, RegistrySource.controlInventory] using final

end

theorem input_history_preserves_inventory
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (descriptor : Fd) (initial next : ControlEffects.Receive.State daemonPid) (before after : world)
    (owned : InventoryOwnership initial.control.registrations (kernel before))
    (history : ChannelEpoch.InputHistory io descriptor (SupervisorSource.Ambient io) initial before next after) :
    InventoryOwnership next.control.registrations (kernel after) := by
  induction history with
  | initial => exact owned
  | consumed returned previous ran success ih =>
    exact receive_io_preserves_inventory io runtime names kernel native frames writes control
      descriptor _ _ _ _ returned ih ran success
  | ambient previous activity ih =>
    exact SupervisorRetention.ambient_preserves_inventory_ownership base io errors kernel directories stderr
      ambient lifted runtime _ _ _ ih activity

theorem loop_invocation_preserves_inventory
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (control : NativeBoundary io kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base io errors kernel directories stderr)
    (initial current : SupervisorState) (before after : world)
    (trace : List (Event SuperviseOperation))
    (owned : InventoryOwnership initial.registrations (kernel before))
    (invoked : superviseMachine.Invokes initial trace (.step current))
    (observed : Observes (fun first operation result last => io.execute (superviseInvoke operation)
      first result last) before trace after) :
    InventoryOwnership current.registrations (kernel after) := by
  obtain ⟨next, same, history⟩ := SupervisorSource.loop_invocation_has_input_history io initial current
    before after trace invoked observed
  have final := input_history_preserves_inventory base io lifted runtime errors names kernel native frames
    writes control directories stderr ambient initial.controlFd _ next before after owned history
  have selected := congrArg (fun view : Σ pid, Fd × ControlEffects.Receive.State pid =>
    InventoryOwnership view.2.2.control.registrations (kernel after)) same
  dsimp only [SupervisorSource.inputView] at selected
  exact selected.mpr final

theorem initialized_inventory_ownership (daemonPid : Pid) (daemonHandle controlFd : Fd)
    (guardPgid : Pid) (heartbeatTimeout : UInt64) (retireRequest operationLeases : Option String)
    (state : KernelState) :
    InventoryOwnership
      (SupervisorState.initial daemonPid daemonHandle controlFd guardPgid heartbeatTimeout
        retireRequest operationLeases).registrations state :=
  empty_inventory_ownership guardPgid daemonPid state

end Process.ControlRetention
