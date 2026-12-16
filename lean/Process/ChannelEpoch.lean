module

public import Process.Channel
public import Process.Memory
public import ProcessGuard.ControlEffects
import all Init.System.ST
import all Process.Guard.Client
import all ProcessGuard.Posix
import all ProcessGuard.Replies
import all Process.Ownership

public section

namespace Process.ChannelEpoch

open Process.Effect Process.Guard.Client Process.Guard.Client.Client
open ProcessGuard ProcessGuard.Posix

-- IO's throw is definitionally a throw at Empty followed by elimination.
-- Bind inversion therefore rules out a return without any extra IO laws.
private theorem throw_no_return (semantics : MonadSemantics IO world)
    (error : IO.Error) (before after : world) (value : α)
    (execution : semantics.execute (throw error) before value after) : False := by
  have raised : semantics.execute ((throw error : IO Empty) >>= fun e => e.elim) before value after :=
    execution
  obtain ⟨_, impossible, _⟩ := semantics.bind_inv raised
  exact impossible.elim

/-- The production continuation after the descriptor flag operation. -/
def FinishesAdoption (semantics : MonadSemantics IO world)
    (descriptor : Fd) (protection : SysResult Unit) (before : world) (client : Client) (after : world) : Prop :=
  semantics.execute (Client.finishAdoption descriptor protection) before client after

/-- Only successful protection can reach the fresh allocation. The mutex
creation spans this entire continuation, starting at the flag operation's
return and ending at the public client's return. -/
theorem finish_adoption_initializes_protocol (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    (allocation : Memory.AllocationBoundary ProtocolState world semantics memory)
    (descriptor : Fd) (protection : SysResult Unit) (before after : world) (client : Client)
    (execution : FinishesAdoption semantics descriptor protection before client after) :
    protection = .ok () ∧ client.descriptor = descriptor ∧ client.ProtocolCell (fun mutex =>
      semantics.execute (liftM (Std.Mutex.new ProtocolState.initial)) before mutex after ∧
      memory.contents mutex after ProtocolState.initial ∧
      ∀ previous, ¬ memory.contents mutex before previous) := by
  unfold FinishesAdoption Client.finishAdoption at execution
  cases protection with
  | error error =>
    dsimp only at execution
    split at execution
    · exact False.elim (throw_no_return _ _ _ _ _ execution)
    obtain ⟨_, _, _, thrown⟩ := semantics.bind_inv execution
    exact False.elim (throw_no_return _ _ _ _ _ thrown)
  | ok _ =>
    obtain ⟨allocatedAt, mutex, created, returned⟩ := semantics.bind_inv execution
    obtain ⟨same, unchanged⟩ := semantics.pure_inv returned
    cases same
    cases unchanged
    exact ⟨rfl, rfl, created, allocation.initialized created, allocation.fresh created⟩

/-- Descriptor setup and mutex allocation are consecutive actual IO actions.
The world can record changes to descriptor flags independently of the cell. -/
theorem client_initializes_protocol (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    (allocation : Memory.AllocationBoundary ProtocolState world semantics memory)
    (descriptor : Fd) (before after : world) (client : Client)
    (execution : semantics.execute (Client.ofDescriptor descriptor) before client after) :
    client.descriptor = descriptor ∧ client.ProtocolCell (fun mutex =>
      ∃ prepared, semantics.execute (Posix.setCloseOnExec descriptor) before (.ok ()) prepared ∧
        semantics.execute (liftM (Std.Mutex.new ProtocolState.initial)) prepared mutex after ∧
        memory.contents mutex after ProtocolState.initial ∧
        ∀ previous, ¬ memory.contents mutex prepared previous) := by
  obtain ⟨prepared, protection, checked, initialized⟩ := semantics.bind_inv execution
  obtain ⟨rfl, same, allocated⟩ := finish_adoption_initializes_protocol semantics memory allocation descriptor
    protection prepared after client initialized
  exact ⟨same, prepared, checked, allocated⟩

/-- Successful protection preserves the other flags on the adopted descriptor. -/
theorem close_on_exec_uses_descriptor_flags (semantics : MonadSemantics IO world)
    (descriptor : Fd) (before after : world)
    (protectedFd : semantics.execute (Posix.setCloseOnExec descriptor) before (.ok ()) after) :
    ∃ readAt flags result,
      semantics.execute (Native.fcntlGetRaw descriptor Constants.fGetFd) before (.ok flags) readAt ∧
      semantics.execute (Native.fcntlSetRaw descriptor Constants.fSetFd (flags ||| Constants.fdCloexec))
        readAt (.ok result) after := by
  obtain ⟨readAt, read, got, rest⟩ := semantics.bind_inv protectedFd
  cases read with
  | error _ =>
    obtain ⟨impossible, _⟩ := semantics.pure_inv rest
    cases impossible
  | ok flags =>
    obtain ⟨writtenAt, written, set, returned⟩ := semantics.bind_inv rest
    obtain ⟨result, rfl⟩ := semantics.pure_inv returned
    cases written with
    | error _ => cases result
    | ok value => exact ⟨readAt, flags, value, got, set⟩

/-- In a projection that omits descriptor flags, the mutex allocation
spans the entire adoption in the projected world. -/
theorem client_initializes_protocol_projected (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    (allocation : Memory.AllocationBoundary ProtocolState world semantics memory)
    (descriptor : Fd) (before after : world) (client : Client)
    (execution : semantics.execute (Client.ofDescriptor descriptor) before client after)
    (flagsUnobserved : ∀ readAt flags result prepared,
      semantics.execute (Native.fcntlGetRaw descriptor Constants.fGetFd) before (.ok flags) readAt →
      semantics.execute (Native.fcntlSetRaw descriptor Constants.fSetFd (flags ||| Constants.fdCloexec))
        readAt (.ok result) prepared → prepared = before) :
    client.descriptor = descriptor ∧ client.ProtocolCell (fun mutex =>
      semantics.execute (liftM (Std.Mutex.new ProtocolState.initial)) before mutex after ∧
      memory.contents mutex after ProtocolState.initial ∧
      ∀ previous, ¬ memory.contents mutex before previous) := by
  obtain ⟨same, prepared, protectedFd, initialized⟩ :=
    client_initializes_protocol semantics memory allocation descriptor before after client execution
  obtain ⟨readAt, flags, result, got, set⟩ :=
    close_on_exec_uses_descriptor_flags semantics descriptor before prepared protectedFd
  cases flagsUnobserved readAt flags result prepared got set
  exact ⟨same, initialized⟩

theorem frame_run_has_native_history (semantics : MonadSemantics IO world)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (executed : semantics.execute (ControlEffects.run descriptor state bytes) before returned after) :
    ∃ trace, Executes (ControlEffects.frame descriptor state bytes) trace returned.val ∧
      Observes (fun {α} first (operation : ControlEffects.Operation daemonPid α) result last =>
        semantics.execute (ControlEffects.invoke operation) first result last) before trace after :=
  Program.interpret_refines semantics _ ControlEffects.invoke (fun observed => observed)
    (ControlEffects.frame descriptor state bytes) before after returned executed

/-- A parsed custody frame runs the original command's actual custody interpreter. -/
theorem frame_run_custody (semantics : MonadSemantics IO world)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (command : Request) (notPing : command ≠ .ping)
    (parsed : parseRequestBytes bytes = .ok command) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (executed : semantics.execute (ControlEffects.run descriptor state bytes) before returned after) :
    ∃ checked : CustodyEffects.Checked (CustodyEffects.program descriptor state.registrations command),
      semantics.execute
        ((CustodyEffects.program descriptor state.registrations command).interpret CustodyEffects.invoke)
        before checked after ∧
      returned.val = (match checked.val with
        | .continue registrations => .continue { state with registrations }
        | .fatal registrations => .fatal { state with registrations }) := by
  obtain ⟨trace, followed, observed⟩ := frame_run_has_native_history semantics descriptor state bytes
    before after returned executed
  simp only [ControlEffects.frame, parsed,
    ControlEffects.request_is_one_dispatch descriptor state command notPing] at followed
  cases followed with
  | call finished =>
    obtain ⟨rfl, value⟩ := executes_done_iff.mp finished
    cases observed with
    | cons actual rest =>
      cases rest
      exact ⟨_, actual, value⟩

theorem receive_io_framing (semantics : MonadSemantics IO world)
    (descriptor : Fd) (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state))
    (success : returned.val = .consumed next)
    (execution : semantics.execute (ControlEffects.Receive.run descriptor state) before returned after) :
    (next = state ∧ semantics.execute
      (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
      before (.error Errno.interrupted) after) ∨
    ∃ (bytes : ByteArray) (readAt : world)
      (handled : {value // ∃ trace, (ControlEffects.Frames.machine descriptor (state.framer.feed bytes).frames).Executes
        (0, state.control) trace value}),
      bytes.isEmpty = false ∧ (state.framer.feed bytes).error = none ∧
      next.framer = (state.framer.feed bytes).framer ∧ handled.val = .continue next.control ∧
      semantics.execute
        (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize))) before (.ok bytes) readAt ∧
      semantics.execute (ControlEffects.Frames.run descriptor state.control (state.framer.feed bytes).frames 0)
        readAt handled after := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics
    (fun before operation result after => semantics.execute (ControlEffects.Receive.invoke operation) before result after)
    ControlEffects.Receive.invoke (fun observed => observed) (ControlEffects.Receive.program descriptor state)
    before after returned execution
  rw [success] at followed
  rcases ControlEffects.Receive.consumed_frames descriptor state next trace followed with
    ⟨same, exactTrace⟩ | ⟨bytes, handled, nonempty, valid, nextFrame, continued, exactTrace⟩
  · rw [exactTrace] at observed
    cases observed with
    | cons read rest => cases rest; exact .inl ⟨same, read⟩
  · rw [exactTrace] at observed
    cases observed with
    | cons read rest =>
      cases rest with
      | cons ran rest =>
        cases rest
        exact .inr ⟨bytes, _, handled, nonempty, valid, nextFrame, continued, read, ran⟩

inductive ReceiveHistory (semantics : MonadSemantics IO world) (descriptor : Fd)
    (initial : ControlEffects.Receive.State daemonPid) (started : world) :
    ControlEffects.Receive.State daemonPid → world → Prop where
  | initial : ReceiveHistory semantics descriptor initial started initial started
  | consumed (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)) :
      ReceiveHistory semantics descriptor initial started state before →
      semantics.execute (ControlEffects.Receive.run descriptor state) before returned after →
      returned.val = .consumed next → ReceiveHistory semantics descriptor initial started next after

inductive InputHistory (semantics : MonadSemantics IO world) (descriptor : Fd)
    (quiet : world → world → Prop) (initial : ControlEffects.Receive.State daemonPid) (started : world) :
    ControlEffects.Receive.State daemonPid → world → Prop where
  | initial : InputHistory semantics descriptor quiet initial started initial started
  | consumed (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)) :
      InputHistory semantics descriptor quiet initial started state before →
      semantics.execute (ControlEffects.Receive.run descriptor state) before returned after →
      returned.val = .consumed next → InputHistory semantics descriptor quiet initial started next after
  | ambient : InputHistory semantics descriptor quiet initial started state before → quiet before after →
      InputHistory semantics descriptor quiet initial started state after

theorem ReceiveHistory.with_ambient (semantics : MonadSemantics IO world) (descriptor : Fd)
    (quiet : world → world → Prop) (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ReceiveHistory semantics descriptor initial started state after) :
    InputHistory semantics descriptor quiet initial started state after := by
  induction history with
  | initial => exact .initial
  | consumed returned previous ran success ih => exact .consumed returned ih ran success

theorem InputHistory.append (semantics : MonadSemantics IO world) (descriptor : Fd)
    (quiet : world → world → Prop) (initial middle final : ControlEffects.Receive.State daemonPid)
    (started between after : world)
    (first : InputHistory semantics descriptor quiet initial started middle between)
    (second : InputHistory semantics descriptor quiet middle between final after) :
    InputHistory semantics descriptor quiet initial started final after := by
  induction second with
  | initial => exact first
  | consumed returned previous ran success ih => exact .consumed returned ih ran success
  | ambient previous silent ih => exact .ambient ih silent

theorem receive_history_frames (semantics : MonadSemantics IO world) (descriptor : Fd)
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ReceiveHistory semantics descriptor initial started state after) :
    ∃ bytes frames, Framer.Delivered initial.framer bytes state.framer frames := by
  induction history with
  | initial => exact ⟨ByteArray.empty, #[], .empty⟩
  | consumed returned previous ran success ih =>
    obtain ⟨bytes, frames, delivered⟩ := ih
    rcases receive_io_framing semantics descriptor _ _ _ _ returned success ran with
      ⟨same, _⟩ | ⟨chunk, _, _, _, valid, nextFrame, _, _, _⟩
    · cases same
      exact ⟨bytes, frames, delivered⟩
    · exact ⟨bytes ++ chunk, _, nextFrame ▸ Framer.Delivered.chunk bytes _ frames chunk delivered valid⟩

/-- Throwing an IO exception has no successful returned execution. -/
structure ThrowBoundary (semantics : MonadSemantics IO world) : Prop where
  throw_inv : ∀ {α : Type} {error : IO.Error} {before after : world} {returned : α},
    ¬ semantics.execute (throw error : IO α) before returned after

/-- A returned request acquired exactly the client's protocol mutex and ran
the production transaction body at that acquired world's cell value. -/
theorem requestChecked_has_locked_execution
    (semantics : MonadSemantics IO world) (catching : CatchBoundary IO semantics)
    (throwing : ThrowBoundary semantics) (memory : Memory.Boundary ProtocolState world semantics)
    (client : Client) (request : Request) (before after : world)
    (returned : CheckedRequest client request)
    (executed : semantics.execute (client.requestChecked request) before returned after) :
    ∃ lockedBefore lockedAfter initial final,
      client.ProtocolCell (fun mutex => memory.enter mutex before lockedBefore ∧
        memory.leave mutex lockedAfter after ∧ memory.contents mutex lockedBefore initial ∧
        memory.contents mutex lockedAfter final) ∧
      client.ExecutesRequestBody request memory.atomic (lockedBefore, initial) returned (lockedAfter, final) := by
  unfold Client.requestChecked at executed
  rcases catching.catch_inv executed with ran | ⟨failedAt, error, handled⟩
  · obtain ⟨first, last, initial, final, entered, left, read, written, body⟩ := memory.lock_inv ran
    exact ⟨first, last, initial, final, ⟨entered, left, read, written⟩, body⟩
  · obtain ⟨closedAt, ignored, cleanup, thrown⟩ := semantics.bind_inv handled
    exact False.elim (throwing.throw_inv thrown)

/-- Individual client effects retain their actual native IO actions and cell
updates. No correspondence between request and response is assumed here. -/
def ClientStep (semantics : MonadSemantics IO world) :
    {α : Type} → (world × ProtocolState) → RequestEffects.Operation α → α →
      (world × ProtocolState) → Prop
  | _, before, .publish state, _, after => after = (before.1, state)
  | _, before, .write descriptor bytes, returned, after =>
      after.2 = before.2 ∧ semantics.execute (Posix.writeAll descriptor bytes) before.1 returned after.1
  | _, before, .read descriptor, returned, after =>
      after.2 = before.2 ∧ semantics.execute (ReplyEffects.checked descriptor) before.1 returned after.1
  | _, before, .close descriptor, returned, after =>
      after.2 = before.2 ∧ semantics.execute (Posix.close descriptor) before.1 returned after.1

theorem client_invoke_refines (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    {α : Type} {operation : RequestEffects.Operation α} {before after : world × ProtocolState}
    {returned : α}
    (executed : RequestEffects.Executed memory.atomic operation before returned after) :
    ClientStep semantics before operation returned after := by
  cases operation with
  | publish state => exact memory.set_inv executed
  | write descriptor bytes => exact memory.lift_inv executed
  | read descriptor => exact memory.lift_inv executed
  | close descriptor => exact memory.lift_inv executed

theorem requestBody_has_native_history (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (returned : CheckedRequest client request)
    (executed : client.ExecutesRequestBody request memory.atomic before returned after) :
    ∃ trace, Executes (RequestEffects.program client.descriptor before.2 request) trace returned.val ∧
      Observes (ClientStep semantics) before trace after := by
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv executed
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  subst current
  subst readAt
  obtain ⟨finishedAt, checked, ran, returnedExecution⟩ := memory.atomic.bind_inv continued
  obtain ⟨same, unchanged⟩ := memory.atomic.pure_inv returnedExecution
  subst returned
  subst finishedAt
  exact Program.interpret_refines memory.atomic (ClientStep semantics) RequestEffects.invoke
    (client_invoke_refines semantics memory) _ before after checked ran

theorem release_checked_request (semantics : MonadSemantics IO world)
    (client : Client) (token : RegistrationToken) (before after : world)
    (returned : CheckedRelease token) (success : returned.value = .ok .released)
    (execution : semantics.execute (client.releaseChecked token) before returned after) :
    ∃ checked : CheckedRequest client (.release token),
      checked.val = .ok (.release false) ∧
      semantics.execute (client.requestChecked (.release token)) before checked after := by
  obtain ⟨readAt, checked, ran, projected⟩ := semantics.bind_inv execution
  dsimp only at projected
  split at projected <;> obtain ⟨same, unchanged⟩ := semantics.pure_inv projected
  all_goals cases same
  all_goals try cases success
  · rename_i value
    cases unchanged
    exact ⟨checked, value, ran⟩

theorem register_checked_request (semantics : MonadSemantics IO world)
    (client : Client) (group : ProcessGroupId) (before after : world)
    (registered : Σ token, Registered group token)
    (execution : semantics.execute (client.registerChecked group) before (.ok registered) after) :
    ∃ checked : CheckedRequest client (.register group),
      checked.val = .ok (.registered registered.1) ∧
      semantics.execute (client.requestChecked (.register group)) before checked after := by
  obtain ⟨readAt, checked, ran, projected⟩ := semantics.bind_inv execution
  split at projected
  · rename_i token value
    obtain ⟨same, unchanged⟩ := semantics.pure_inv projected
    cases same
    cases unchanged
    exact ⟨checked, value, ran⟩
  all_goals cases (semantics.pure_inv projected).1

theorem acknowledge_checked_request (semantics : MonadSemantics IO world)
    (client : Client) (request : Request) (unexpected : String) (before after : world)
    (receipt : Acknowledged request)
    (execution : semantics.execute (client.acknowledgeChecked request unexpected) before (.ok receipt) after) :
    ∃ checked : CheckedRequest client request,
      checked.val = .ok .acknowledged ∧ semantics.execute (client.requestChecked request) before checked after := by
  obtain ⟨readAt, checked, ran, projected⟩ := semantics.bind_inv execution
  split at projected
  · rename_i value
    obtain ⟨_, unchanged⟩ := semantics.pure_inv projected
    cases unchanged
    exact ⟨checked, value, ran⟩
  all_goals cases (semantics.pure_inv projected).1

/-- A successful critical section advances one epoch and contains the exact
native write followed by the exact native response reader, on one descriptor. -/
theorem requestBody_success_sequence (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world semantics)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (returned : CheckedRequest client request) (result : Result)
    (success : returned.val = .ok result)
    (executed : client.ExecutesRequestBody request memory.atomic before returned after) :
    ∃ (awaiting : ProtocolState) (reply : Reply) (writtenAt : world)
      (received : {value : Except Error Reply //
        ∃ trace, (ReplyEffects.machine client.descriptor).Executes ResponseAccumulator.empty trace value}),
      before.2.beginRequest = .ok awaiting ∧
      checkReply request reply = .ok result ∧ received.val = .ok reply ∧
      semantics.execute (Posix.writeAll client.descriptor request.encode) before.1 (.ok ()) writtenAt ∧
      semantics.execute (ReplyEffects.checked client.descriptor) writtenAt received after.1 ∧
      after.2 = awaiting.settle ∧ awaiting.issued = before.2.issued + 1 := by
  obtain ⟨trace, followed, observed⟩ := requestBody_has_native_history semantics memory
    client request before after returned executed
  rw [success] at followed
  obtain ⟨awaiting, reply, began, accepted, reads, received, value, exactTrace⟩ :=
    RequestEffects.success_corresponds client.descriptor before.2 request trace result followed
  rw [exactTrace] at observed
  cases observed with
  | cons published rest =>
    change _ = (before.1, awaiting) at published
    subst published
    cases rest with
    | cons written rest =>
      obtain ⟨writeCell, write⟩ := written
      cases rest with
      | cons read rest =>
        obtain ⟨readCell, read⟩ := read
        cases rest with
        | cons settled rest =>
          cases rest
          change _ = (_, awaiting.settle) at settled
          have worldEq := congrArg Prod.fst settled
          have cellEq := congrArg Prod.snd settled
          refine ⟨awaiting, reply, _, received, began, accepted, value, write, ?_, cellEq, ?_⟩
          · simpa only [worldEq] using read
          · exact (ProtocolState.begin_issues_exactly_one _ _ began).2.1

theorem request_body_emits_request (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (memory : Memory.Boundary ProtocolState world semantics)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary semantics journal)
    (client : Client) (request : Request)
    (reads : Channel.ReadFrameBoundary semantics (journal client.descriptor))
    (before after : world × ProtocolState) (returned : CheckedRequest client request)
    (result : Result) (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after) :
    Nonempty (Request.Encoding request) ∧
      journal client.descriptor after.1 = journal client.descriptor before.1 ++ request.encode.toList := by
  obtain ⟨trace, followed, _⟩ := requestBody_has_native_history semantics memory client request before after returned execution
  rw [success] at followed
  obtain ⟨_, _, writtenAt, reader, _, _, _, written, read, _, _⟩ :=
    requestBody_success_sequence semantics memory client request before after returned result success execution
  have sent := Channel.writeAll_io_appends_journal semantics runtime journal writes client.descriptor
    request.encode before.1 writtenAt written
  have unchanged := Channel.read_io_preserves_observation semantics runtime (journal client.descriptor)
    reads client.descriptor writtenAt after.1 reader read
  exact ⟨RequestEffects.success_has_encoding client.descriptor before.2 request trace result followed,
    unchanged.trans sent⟩

theorem request_body_matches_response (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (memory : Memory.Boundary ProtocolState world semantics)
    (journal : Fd → world → List UInt8) (reads : Channel.ReadJournalBoundary semantics journal)
    (client : Client) (request : Request)
    (writes : Channel.WriteFrameBoundary semantics (journal client.descriptor))
    (before after : world × ProtocolState) (returned : CheckedRequest client request)
    (result : Result) (success : returned.val = .ok result)
    (executed : client.ExecutesRequestBody request memory.atomic before returned after)
    (produced emitted notEmitted : List UInt8) (response : Response)
    (encoding : Response.Encoding response)
    (fifo : (journal client.descriptor after.1).IsPrefix produced)
    (producer : produced = journal client.descriptor before.1 ++ emitted)
    (checkedPrefix : emitted ++ notEmitted = encoding.val.toList) :
    Nonempty (Request.Encoding request) ∧ checkReply request response.reply = .ok result ∧
      journal client.descriptor after.1 = journal client.descriptor before.1 ++ encoding.val.toList ∧
      produced = journal client.descriptor after.1 ∧ notEmitted = [] ∧
      after.2.phase = .ready ∧ after.2.issued = before.2.issued + 1 ∧
      after.2.issued = after.2.settled := by
  obtain ⟨trace, followed, _⟩ := requestBody_has_native_history semantics memory client request before after
    returned executed
  rw [success] at followed
  have requestEncoding := RequestEffects.success_has_encoding client.descriptor before.2 request trace result followed
  obtain ⟨awaiting, reply, writtenAt, received, began, accepted, value, written, read, settled, issued⟩ :=
    requestBody_success_sequence semantics memory client request before after returned result success executed
  have preserved := Channel.writeAll_preserves_observation semantics runtime (journal client.descriptor)
    writes client.descriptor request.encode before.1 writtenAt written
  obtain ⟨same, receivedExactly, drained, fullyEmitted⟩ := Channel.read_io_from_written_prefix semantics
    runtime journal reads client.descriptor writtenAt after.1 (journal client.descriptor before.1)
    produced emitted notEmitted response encoding preserved fifo producer checkedPrefix received reply value read
  rw [same] at accepted
  have awaitingPhase := (ProtocolState.begin_issues_exactly_one _ _ began).1
  have ready := ProtocolState.settle_awaiting_closes_the_gap awaiting awaitingPhase
  refine ⟨requestEncoding, accepted, receivedExactly, drained, fullyEmitted, ?_, ?_, ?_⟩
  · simpa only [settled] using ready.1
  · rw [settled]
    unfold ProtocolState.settle
    split <;> exact issued
  · simpa only [settled] using ready.2

structure FramedCommand (wire : ByteArray) (descriptor : Fd)
    (state : ControlEffects.State daemonPid) (command : Request) where
  consumed : ByteArray
  pending : ByteArray
  bytes : consumed ++ pending = wire
  framer : Framer
  frames : Array ByteArray
  delivery : Framer.Delivered Framer.empty consumed framer frames
  selected : ByteArray
  member : selected ∈ frames
  trace : List (Event (ControlEffects.Operation daemonPid))
  dispatch : InvokesWhere (ControlEffects.Operation.Dispatches descriptor state.registrations command)
    (ControlEffects.frame descriptor state selected) trace

theorem request_body_matches_send (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (memory : Memory.Boundary ProtocolState world semantics)
    (received sent : Fd → world → List UInt8)
    (reads : Channel.ReadJournalBoundary semantics received)
    (client : Client) (request : Request)
    (clientWrites : Channel.WriteFrameBoundary semantics (received client.descriptor))
    (before after : world × ProtocolState) (returned : CheckedRequest client request)
    (result : Result) (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after)
    (serverDescriptor : Fd) (writerBefore writerAfter : world) (response : Response) (bytes : ByteArray)
    (sendTrace : List (Event SendEffects.Operation))
    (sending : InvokesWhere (SendEffects.Operation.Writes serverDescriptor bytes)
      (SendEffects.program serverDescriptor response) sendTrace)
    (writeTrace : List (Event WriteEffects.Operation)) (offset : Nat)
    (written : WriteEffects.Writes serverDescriptor bytes 0 writeTrace offset)
    (observed : Observes (Channel.WriteJournalStep sent) writerBefore writeTrace writerAfter)
    (baseline : sent serverDescriptor writerBefore = received client.descriptor before.1)
    (fifo : (received client.descriptor after.1).IsPrefix (sent serverDescriptor writerAfter)) :
    Nonempty (Request.Encoding request) ∧ checkReply request response.reply = .ok result ∧
      sent serverDescriptor writerAfter = received client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = before.2.issued + 1 ∧
      after.2.issued = after.2.settled := by
  obtain ⟨trace, followed, _⟩ := requestBody_has_native_history semantics memory client request before after returned execution
  rw [success] at followed
  have requestEncoding := RequestEffects.success_has_encoding client.descriptor before.2 request trace result followed
  obtain ⟨awaiting, reply, writtenAt, reader, began, accepted, value, write, read, settled, issued⟩ :=
    requestBody_success_sequence semantics memory client request before after returned result success execution
  have preserved := Channel.writeAll_preserves_observation semantics runtime (received client.descriptor)
    clientWrites client.descriptor request.encode before.1 writtenAt write
  obtain ⟨same, drained, _⟩ := Channel.read_io_from_send_prefix semantics runtime received sent reads
    client.descriptor serverDescriptor writtenAt after.1 writerBefore writerAfter response bytes sendTrace sending
    writeTrace offset written observed (baseline.trans preserved.symm) fifo reader reply value read
  rw [same] at accepted
  have ready := ProtocolState.settle_awaiting_closes_the_gap awaiting
    (ProtocolState.begin_issues_exactly_one _ _ began).1
  refine ⟨requestEncoding, accepted, drained, ?_, ?_, ?_⟩
  · simpa only [settled] using ready.1
  · rw [settled]
    unfold ProtocolState.settle
    split <;> exact issued
  · simpa only [settled] using ready.2

theorem framed_command_matches_request (request : Request) (encoding : Request.Encoding request)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (command : Request)
    (origin : FramedCommand request.encode descriptor state command) : command = request := by
  have parsed := Channel.request_prefix_parses request encoding origin.consumed origin.pending origin.bytes
    origin.framer origin.frames origin.delivery origin.selected origin.member
  exact (ControlEffects.frame_dispatches_exact descriptor state origin.selected request command parsed
    origin.trace origin.dispatch).1

theorem framed_command_exhausts_request (request : Request) (encoding : Request.Encoding request)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (command : Request)
    (origin : FramedCommand request.encode descriptor state command) :
    origin.consumed = request.encode ∧ origin.pending.isEmpty = true ∧ origin.framer.pending.isEmpty = true := by
  obtain ⟨suffixEmpty, pendingEmpty⟩ := Channel.request_frame_exhausts_encoding request encoding
    origin.consumed origin.pending origin.bytes origin.framer origin.frames origin.delivery origin.selected origin.member
  have noSuffix : origin.pending = ByteArray.empty := ByteArray.size_eq_zero_iff.mp
    (by simpa [ByteArray.isEmpty] using suffixEmpty)
  exact ⟨by simpa only [noSuffix, ByteArray.append_empty] using origin.bytes, suffixEmpty, pendingEmpty⟩

theorem release_epoch_refines_retirement (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (memory : Memory.Boundary ProtocolState world semantics)
    (journal : Fd → world → List UInt8) (reads : Channel.ReadJournalBoundary semantics journal)
    (client : Client) (token : RegistrationToken)
    (writes : Channel.WriteFrameBoundary semantics (journal client.descriptor))
    (before after : world × ProtocolState) (returned : CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (executed : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (produced emitted notEmitted : List UInt8) (response : Response)
    (encoding : Response.Encoding response)
    (fifo : (journal client.descriptor after.1).IsPrefix produced)
    (producer : produced = journal client.descriptor before.1 ++ emitted)
    (checkedPrefix : emitted ++ notEmitted = encoding.val.toList)
    (serverDescriptor : Fd) (server : ControlEffects.State daemonPid) (command : Request)
    (origin : FramedCommand (Request.release token).encode serverDescriptor server command)
    (names : Ownership.KernelNames) (serverBefore serverAfter : Ownership.KernelState)
    (entry : BoundProcessGroup) (lease : Nat)
    (lookup : server.registrations.findToken? token = some entry)
    (owned : serverBefore.pidfds entry.leaderHandle = some lease)
    (reaped : serverBefore.rootReaped (names.groupOfLease lease) = true)
    (serverTrace : List (Event (CustodyEffects.Operation daemonPid)))
    (sent : InvokesWhere (CustodyEffects.Operation.Sends serverDescriptor response)
      (CustodyEffects.program serverDescriptor server.registrations command) serverTrace)
    (observed : Observes (Ownership.CustodyNativeStep names) serverBefore serverTrace serverAfter) :
    command = .release token ∧ produced = journal client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = before.2.issued + 1 ∧
      ∃ next, entry.phase = .confirmed ∧ server.registrations.remove token = .ok (entry, next) ∧
        serverAfter.rootReaped (names.groupOfLease lease) = true ∧
        serverAfter.groupAlive (names.groupOfLease lease) = false ∧ serverAfter.leaseRetired lease = true := by
  obtain ⟨⟨requestEncoding⟩, accepted, _, drained, _, ready, issued, _⟩ :=
    request_body_matches_response semantics runtime memory journal reads client (.release token) writes
      before after returned (.release false) success executed produced emitted notEmitted response encoding
      fifo producer checkedPrefix
  have exactCommand := framed_command_matches_request (.release token) requestEncoding
    serverDescriptor server command origin
  rw [exactCommand] at sent
  have replyExact := (checkReply_release_exact token response.reply false).mp accepted
  have exactResponse : response = .release false := by
    cases response with
    | ok => simp [Response.reply] at replyExact
    | registered token => simp [Response.reply] at replyExact
    | error error => simp [Response.reply] at replyExact
    | release alive => simpa [Response.reply] using replyExact
  rw [exactResponse] at sent
  exact ⟨exactCommand, drained, ready, issued,
    Ownership.release_response_refines_retirement names serverDescriptor server.registrations token entry lease
      serverBefore serverAfter serverTrace lookup owned reaped sent observed⟩

theorem register_response_refines_custody (names : Ownership.KernelNames)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId)
    (token : RegistrationToken) (identity : Nat) (before after : Ownership.KernelState)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (current : before.currentPid group.value = some identity)
    (sent : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.registered token))
      (CustodyEffects.program descriptor inventory (.register group)) trace)
    (observed : Observes (Ownership.CustodyNativeStep names) before trace after) :
    ∃ (next : RegistrationInventory daemonPid) (descriptor : Fd) (lease : Nat),
      next.findToken? token = some ⟨token, group, descriptor, .tentative⟩ ∧
      names.groupOfLease lease = identity ∧ after.pidfds descriptor = some lease ∧
      after.leaseRetired lease = false ∧ (∀ occupied, before.pidfds occupied ≠ some lease) := by
  obtain ⟨result, next, value, same⟩ := CustodyEffects.register_send_exact descriptor inventory group token trace sent
  rw [same] at observed
  cases observed with
  | cons registered rest =>
    cases rest
    obtain ⟨nativeTrace, ran, native⟩ := registered
    rw [value] at ran
    exact ⟨next, Ownership.register_refines_exact_custody names inventory next group token identity
      before after nativeTrace current ran native⟩

theorem confirm_response_refines_identity (names : Ownership.KernelNames)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (before after : Ownership.KernelState) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (sent : InvokesWhere (CustodyEffects.Operation.Sends descriptor .ok)
      (CustodyEffects.program descriptor inventory (.confirm token)) trace)
    (observed : Observes (Ownership.CustodyNativeStep names) before trace after) :
    before = after ∧ ∃ (next : RegistrationInventory daemonPid) (entry : BoundProcessGroup),
      inventory.findToken? token = some entry ∧
      next.findToken? token = some { entry with phase := .confirmed } ∧
      AdmissionEffects.confirmProgram inventory token = .confirmed next := by
  obtain ⟨next, confirmed, same⟩ := CustodyEffects.confirm_send_exact descriptor inventory token trace sent
  rw [same] at observed
  cases observed
  obtain ⟨entry, previous, selected⟩ := AdmissionEffects.confirm_success_exact inventory next token confirmed
  exact ⟨rfl, next, entry, previous, selected, confirmed⟩

theorem abort_response_refines_retirement (names : Ownership.KernelNames)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (entry : BoundProcessGroup) (lease : Nat) (before after : Ownership.KernelState)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (lookup : inventory.findToken? token = some entry)
    (owned : before.pidfds entry.leaderHandle = some lease)
    (sent : InvokesWhere (CustodyEffects.Operation.Sends descriptor .ok)
      (CustodyEffects.program descriptor inventory (.abort token)) trace)
    (observed : Observes (Ownership.CustodyNativeStep names) before trace after) :
    ∃ next, entry.phase = .tentative ∧ inventory.remove token = .ok (entry, next) ∧
      after.leaseRetired lease = true := by
  obtain ⟨result, next, value, same⟩ := CustodyEffects.abort_send_exact descriptor inventory token trace sent
  rw [same] at observed
  cases observed with
  | cons aborted rest =>
    cases rest
    obtain ⟨nativeTrace, ran, native⟩ := aborted
    rw [value] at ran
    exact ⟨next, Ownership.abort_refines_retirement names inventory next token entry lease before after
      nativeTrace lookup owned ran native⟩

end Process.ChannelEpoch
