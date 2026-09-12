module

public import Process.ChannelEpoch
import all ProcessGuard.GroupEffects
import all ProcessGuard.CustodyEffects
import all ProcessGuard.Replies
import all ProcessGuard.Posix

public section

namespace Process.ControlObservation

open Process.Effect ProcessGuard ProcessGuard.Posix

structure Native (semantics : MonadSemantics IO world) (observe : world → value) : Prop where
  pidfd : ∀ {α} {operation : PidfdEffects.Operation α} {before after result},
    semantics.execute (PidfdEffects.invoke operation) before result after → observe after = observe before
  close : ∀ {descriptor before after result},
    semantics.execute (Posix.close descriptor) before result after → observe after = observe before
  write : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
    semantics.execute (WriteEffects.invoke operation) before result after → observe after = observe before
  clock : ∀ {before after result},
    semantics.execute Posix.monotonicMilliseconds before result after → observe after = observe before

theorem program_preserves (semantics : MonadSemantics IO world) (observe : world → value)
    {Op : Type → Type} {α : Type} (program : Program Op α) (invoke : ∀ {β}, Op β → IO β)
    (leaf : ∀ {β} {operation : Op β} {before after result},
      semantics.execute (invoke operation) before result after → observe after = observe before)
    (before after : world) (returned : CustodyEffects.Checked program)
    (execution : semantics.execute (program.interpret invoke) before returned after) : observe after = observe before := by
  obtain ⟨trace, _, observed⟩ := Program.interpret_refines semantics
    (fun before _ _ after => observe after = observe before) invoke leaf program before after returned execution
  exact observes_preserves _ (fun state => observe state = observe before)
    (fun previous step => step.trans previous) rfl observed

theorem program_value_preserves (semantics : MonadSemantics IO world) (observe : world → value)
    {Op : Type → Type} {α : Type} (program : Program Op α) (invoke : ∀ {β}, Op β → IO β)
    (leaf : ∀ {β} {operation : Op β} {before after result},
      semantics.execute (invoke operation) before result after → observe after = observe before)
    (before after : world) (returned : α)
    (execution : semantics.execute (do pure (← program.interpret invoke).val) before returned after) :
    observe after = observe before := by
  obtain ⟨trace, _, observed⟩ := Program.interpretValue_refines semantics
    (fun before _ _ after => observe after = observe before) invoke leaf program before after returned execution
  exact observes_preserves _ (fun state => observe state = observe before)
    (fun previous step => step.trans previous) rfl observed

theorem admission_leaf_preserves (semantics : MonadSemantics IO world) (observe : world → value)
    (native : Native semantics observe) {α} {operation : AdmissionEffects.Operation α}
    {before after result}
    (execution : semantics.execute (AdmissionEffects.invoke operation) before result after) :
    observe after = observe before := by
  cases operation with
  | «open» group => exact program_value_preserves semantics observe _ PidfdEffects.invoke native.pidfd _ _ _ execution
  | close descriptor => exact native.close execution

theorem group_leaf_preserves (semantics : MonadSemantics IO world) (observe : world → value)
    (native : Native semantics observe) {α} {operation : GroupEffects.Operation α}
    {before after result}
    (execution : semantics.execute (GroupEffects.invoke operation) before result after) :
    observe after = observe before := by
  cases operation with
  | signal entry signal => exact program_value_preserves semantics observe _ PidfdEffects.invoke native.pidfd _ _ _ execution
  | probe entry => exact program_value_preserves semantics observe _ PidfdEffects.invoke native.pidfd _ _ _ execution
  | close entry => exact native.close execution

theorem write_all_preserves (semantics : MonadSemantics IO world) (runtime : Machine.LoopBoundary semantics)
    (observe : world → value) (native : Native semantics observe) (descriptor : Fd) (bytes : ByteArray)
    (before after : world) (returned : SysResult Unit)
    (execution : semantics.execute (writeAll descriptor bytes) before returned after) : observe after = observe before := by
  unfold writeAll at execution
  split at execution
  · obtain ⟨_, unchanged⟩ := semantics.pure_inv execution
    exact congrArg observe unchanged
  · obtain ⟨finishedAt, checked, ran, returned⟩ := semantics.bind_inv execution
    obtain ⟨_, unchanged⟩ := semantics.pure_inv returned
    cases unchanged
    obtain ⟨trace, _, observed⟩ := Machine.interpret_refines semantics runtime
      (fun before _ _ after => observe after = observe before)
      (WriteEffects.machine descriptor bytes) WriteEffects.invoke native.write 0 before after checked ran
    exact observes_preserves _ (fun state => observe state = observe before)
      (fun previous step => step.trans previous) rfl observed

theorem send_preserves (semantics : MonadSemantics IO world) (runtime : Machine.LoopBoundary semantics)
    (observe : world → value) (native : Native semantics observe)
    (descriptor : Fd) (response : Response) (before after : world)
    (returned : CustodyEffects.Checked (SendEffects.program descriptor response))
    (execution : semantics.execute ((SendEffects.program descriptor response).interpret SendEffects.invoke)
      before returned after) : observe after = observe before := by
  apply program_preserves semantics observe _ SendEffects.invoke _ before after returned execution
  intro α operation before after result execution
  cases operation with
  | write descriptor bytes => exact write_all_preserves semantics runtime observe native descriptor bytes _ _ _ execution

theorem custody_preserves (semantics : MonadSemantics IO world) (runtime : Machine.LoopBoundary semantics)
    (observe : world → value) (native : Native semantics observe)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) (before after : world)
    (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (execution : semantics.execute ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      before returned after) : observe after = observe before := by
  apply program_preserves semantics observe _ CustodyEffects.invoke _ before after returned execution
  intro α operation before after result execution
  cases operation with
  | register inventory group =>
    exact program_preserves semantics observe _ AdmissionEffects.invoke
      (admission_leaf_preserves semantics observe native) _ _ _ execution
  | abort inventory token =>
    exact program_preserves semantics observe _ AdmissionEffects.invoke
      (admission_leaf_preserves semantics observe native) _ _ _ execution
  | signal inventory token signal =>
    exact program_preserves semantics observe _ GroupEffects.invoke
      (group_leaf_preserves semantics observe native) _ _ _ execution
  | release inventory token =>
    exact program_preserves semantics observe _ GroupEffects.invoke
      (group_leaf_preserves semantics observe native) _ _ _ execution
  | send descriptor response => exact send_preserves semantics runtime observe native descriptor response _ _ _ execution

theorem frame_preserves (semantics : MonadSemantics IO world) (runtime : Machine.LoopBoundary semantics)
    (observe : world → value) (native : Native semantics observe)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (execution : semantics.execute (ControlEffects.run descriptor state bytes) before returned after) :
    observe after = observe before := by
  apply program_preserves semantics observe _ ControlEffects.invoke _ before after returned execution
  intro α operation before after result execution
  cases operation with
  | clock => exact native.clock execution
  | send descriptor response => exact send_preserves semantics runtime observe native descriptor response _ _ _ execution
  | custody descriptor inventory request =>
    exact custody_preserves semantics runtime observe native descriptor inventory request _ _ _ execution

theorem frames_preserve (semantics : MonadSemantics IO world) (runtime : Machine.LoopBoundary semantics)
    (observe : world → value) (native : Native semantics observe)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (frames : Array ByteArray) (index : Nat)
    (before after : world)
    (returned : {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes (index, state) trace value})
    (execution : semantics.execute (ControlEffects.Frames.run descriptor state frames index) before returned after) :
    observe after = observe before := by
  have leaf : ∀ {α} {operation : ControlEffects.Frames.Operation daemonPid α} {before after result},
      semantics.execute (ControlEffects.Frames.invoke operation) before result after → observe after = observe before := by
    intro α operation before after result execution
    cases operation with
    | dispatch descriptor state bytes => exact frame_preserves semantics runtime observe native descriptor state bytes _ _ _ execution
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines semantics runtime
    (fun before _ _ after => observe after = observe before) (ControlEffects.Frames.machine descriptor frames)
    ControlEffects.Frames.invoke leaf (index, state) before after returned execution
  exact observes_preserves _ (fun state => observe state = observe before)
    (fun previous step => step.trans previous) rfl observed

structure ReadJournalBoundary (semantics : MonadSemantics IO world)
    (journal : Fd → world → List UInt8) : Prop where
  native : ∀ {descriptor count before after result},
    semantics.execute (Posix.read descriptor count) before result after →
      match result with
      | .error _ => journal descriptor after = journal descriptor before
      | .ok bytes => journal descriptor after = journal descriptor before ++ bytes.toList

theorem input_history_bytes (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (frames : Native semantics (journal descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after → journal descriptor after = journal descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ChannelEpoch.InputHistory semantics descriptor quiet initial started state after) :
    ∃ bytes completed,
      Framer.Delivered initial.framer bytes state.framer completed ∧
      journal descriptor after = journal descriptor started ++ bytes.toList := by
  induction history with
  | initial => exact ⟨ByteArray.empty, #[], .empty, by simp [Channel.bytes_toList]⟩
  | consumed returned previous ran success ih =>
    obtain ⟨bytes, completed, delivered, received⟩ := ih
    rcases ChannelEpoch.receive_io_framing semantics descriptor _ _ _ _ returned success ran with
      ⟨same, interrupted⟩ | ⟨chunk, readAt, handled, _, valid, nextFrame, _, read, dispatched⟩
    · cases same
      exact ⟨bytes, completed, delivered, (reads.native interrupted).trans received⟩
    · have consumed := reads.native read
      have noMoreReads := frames_preserve semantics runtime (journal descriptor) frames descriptor _ _ 0
        readAt _ handled dispatched
      refine ⟨bytes ++ chunk, _, nextFrame ▸ Framer.Delivered.chunk bytes _ completed chunk delivered valid, ?_⟩
      rw [noMoreReads, consumed, received, List.append_assoc]
      simp only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append]
  | ambient previous activity ih =>
    obtain ⟨bytes, completed, delivered, received⟩ := ih
    exact ⟨bytes, completed, delivered, (silent _ _ activity).trans received⟩

theorem receive_history_bytes (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (frames : Native semantics (journal descriptor))
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ChannelEpoch.ReceiveHistory semantics descriptor initial started state after) :
    ∃ bytes completed,
      Framer.Delivered initial.framer bytes state.framer completed ∧
      journal descriptor after = journal descriptor started ++ bytes.toList :=
  input_history_bytes semantics runtime journal descriptor reads frames Eq (fun _ _ same => congrArg _ same.symm)
    initial state started after (history.with_ambient semantics descriptor Eq initial state started after)

theorem frames_prefix_preserves (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (observe : world → value)
    (native : Native semantics observe) (before after : world)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (observed : Observes (fun {α} first (operation : ControlEffects.Frames.Operation daemonPid α) result last =>
      semantics.execute (ControlEffects.Frames.invoke operation) first result last) before trace after) :
    observe after = observe before := by
  apply observes_preserves _ (fun state => observe state = observe before) _ rfl observed
  intro α first last operation result previous executed
  cases operation with
  | dispatch descriptor state bytes =>
    exact (frame_preserves semantics runtime observe native descriptor state bytes first last result executed).trans previous

theorem receive_history_completes_request (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (native : Native semantics (journal descriptor))
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (empty : initial.framer = Framer.empty)
    (history : ChannelEpoch.ReceiveHistory semantics descriptor initial started state after)
    (request : Request) (encoding : Request.Encoding request)
    (consumed : journal descriptor after = journal descriptor started ++ request.encode.toList) :
    state.framer = Framer.empty := by
  obtain ⟨bytes, frames, delivered, observed⟩ :=
    receive_history_bytes semantics runtime journal descriptor reads native initial state started after history
  have sameList := List.append_cancel_left (observed.symm.trans consumed)
  have sameBytes : bytes = request.encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [Channel.bytes_toList] using sameList
  rw [empty, sameBytes] at delivered
  have batched := Framer.delivered_exact delivered
  have noPending := encoding.pending
  rw [batched] at noPending
  exact Framer.eq_empty_of_pending_empty state.framer noPending

theorem input_dispatch_refines_request (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (native : Native semantics (journal descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after → journal descriptor after = journal descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started before readAt dispatchAt : world)
    (empty : initial.framer = Framer.empty)
    (history : ChannelEpoch.InputHistory semantics descriptor quiet initial started state before)
    (request : Request) (encoding : Request.Encoding request) (frames : Array ByteArray)
    (receiveTrace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (receiving : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
      (ControlEffects.Receive.program descriptor state) receiveTrace)
    (received : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
      semantics.execute (ControlEffects.Receive.invoke operation) first result last) before receiveTrace readAt)
    (frameTrace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (current : ControlEffects.State daemonPid) (selected : ByteArray)
    (selecting : (ControlEffects.Frames.machine descriptor frames).Invokes (0, state.control) frameTrace
      (.dispatch descriptor current selected))
    (framed : Observes (fun {α} first (operation : ControlEffects.Frames.Operation daemonPid α) result last =>
      semantics.execute (ControlEffects.Frames.invoke operation) first result last) readAt frameTrace dispatchAt)
    (command : Request) (dispatchTrace : List (Event (ControlEffects.Operation daemonPid)))
    (dispatching : InvokesWhere (ControlEffects.Operation.Dispatches descriptor current.registrations command)
      (ControlEffects.frame descriptor current selected) dispatchTrace)
    (fifo : (journal descriptor readAt).IsPrefix (journal descriptor started ++ request.encode.toList)) :
    ∃ origin : ChannelEpoch.FramedCommand request.encode descriptor current command,
      origin.consumed = request.encode ∧ origin.framer.pending.isEmpty = true ∧ command = request ∧
      journal descriptor dispatchAt = journal descriptor started ++ request.encode.toList := by
  obtain ⟨bytes, completed, delivered, previous⟩ :=
    input_history_bytes semantics runtime journal descriptor reads native quiet silent initial state started before history
  rw [empty] at delivered
  obtain ⟨_, _, chunk, _, framesEq, traceEq⟩ := ControlEffects.Receive.frames_invocation_source
    descriptor descriptor state state.control frames receiveTrace receiving
  rw [traceEq] at received
  have readBytes : journal descriptor readAt = journal descriptor before ++ chunk.toList := by
    cases received with
    | cons read rest => cases rest; exact reads.native read
  have input : journal descriptor readAt = journal descriptor started ++ (bytes ++ chunk).toList := by
    rw [readBytes, previous, List.append_assoc]
    simp only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append]
  obtain ⟨suffix, remaining⟩ := fifo
  rw [input, List.append_assoc] at remaining
  have parts := List.append_cancel_left remaining
  let tail : ByteArray := ⟨suffix.toArray⟩
  have encoded : (bytes ++ chunk) ++ tail = request.encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append, tail,
      List.toList_toArray] using parts
  have allValid : (Framer.empty.feed (bytes ++ chunk)).error = none :=
    Framer.feed_prefix_valid _ _ tail (by rw [encoded]; exact encoding.framing)
  have batched := Framer.delivered_exact delivered
  have chunkValid : (state.framer.feed chunk).error = none := by
    rw [Framer.feed_append _ _ _ (by rw [batched]), batched] at allValid
    exact allValid
  have combined := Framer.Delivered.chunk bytes state.framer completed chunk delivered chunkValid
  have selectedMember := (ControlEffects.Frames.machine_dispatch_origin descriptor frames
    (0, state.control) frameTrace (.dispatch descriptor current selected) selecting).2
  rw [framesEq] at selectedMember
  have member : selected ∈ completed ++ (state.framer.feed chunk).frames := by simp [selectedMember]
  let origin : ChannelEpoch.FramedCommand request.encode descriptor current command :=
    ⟨bytes ++ chunk, tail, encoded, _, _, combined, selected, member, dispatchTrace, dispatching⟩
  obtain ⟨whole, _, noPending⟩ := ChannelEpoch.framed_command_exhausts_request request encoding
    descriptor current command origin
  refine ⟨origin, whole, noPending,
    ChannelEpoch.framed_command_matches_request request encoding descriptor current command origin, ?_⟩
  rw [frames_prefix_preserves semantics runtime (journal descriptor) native readAt dispatchAt frameTrace framed, input]
  change bytes ++ chunk = request.encode at whole
  rw [whole]

theorem receive_dispatch_refines_request (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (native : Native semantics (journal descriptor))
    (initial state : ControlEffects.Receive.State daemonPid) (started before readAt dispatchAt : world)
    (empty : initial.framer = Framer.empty)
    (history : ChannelEpoch.ReceiveHistory semantics descriptor initial started state before)
    (request : Request) (encoding : Request.Encoding request) (frames : Array ByteArray)
    (receiveTrace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (receiving : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
      (ControlEffects.Receive.program descriptor state) receiveTrace)
    (received : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
      semantics.execute (ControlEffects.Receive.invoke operation) first result last) before receiveTrace readAt)
    (frameTrace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (current : ControlEffects.State daemonPid) (selected : ByteArray)
    (selecting : (ControlEffects.Frames.machine descriptor frames).Invokes (0, state.control) frameTrace
      (.dispatch descriptor current selected))
    (framed : Observes (fun {α} first (operation : ControlEffects.Frames.Operation daemonPid α) result last =>
      semantics.execute (ControlEffects.Frames.invoke operation) first result last) readAt frameTrace dispatchAt)
    (command : Request) (dispatchTrace : List (Event (ControlEffects.Operation daemonPid)))
    (dispatching : InvokesWhere (ControlEffects.Operation.Dispatches descriptor current.registrations command)
      (ControlEffects.frame descriptor current selected) dispatchTrace)
    (fifo : (journal descriptor readAt).IsPrefix (journal descriptor started ++ request.encode.toList)) :
    ∃ origin : ChannelEpoch.FramedCommand request.encode descriptor current command,
      origin.consumed = request.encode ∧ origin.framer.pending.isEmpty = true ∧ command = request ∧
      journal descriptor dispatchAt = journal descriptor started ++ request.encode.toList :=
  input_dispatch_refines_request semantics runtime journal descriptor reads native Eq
    (fun _ _ same => congrArg _ same.symm) initial state started before readAt dispatchAt empty
    (history.with_ambient semantics descriptor Eq initial state started before)
    request encoding frames receiveTrace receiving received frameTrace current selected selecting framed
    command dispatchTrace dispatching fifo

/-- A suspended server dispatch, retaining the completed receives and actual
native prefixes that reached its current command. -/
structure RequestDispatch (semantics : MonadSemantics IO world) (descriptor : Fd)
    (initial : ControlEffects.Receive.State daemonPid) (started : world) where
  state : ControlEffects.Receive.State daemonPid
  before : world
  readAt : world
  dispatchAt : world
  quiet : world → world → Prop
  history : ChannelEpoch.InputHistory semantics descriptor quiet initial started state before
  frames : Array ByteArray
  receiveTrace : List (Event (ControlEffects.Receive.Operation daemonPid))
  receiving : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
    (ControlEffects.Receive.program descriptor state) receiveTrace
  received : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
    semantics.execute (ControlEffects.Receive.invoke operation) first result last) before receiveTrace readAt
  frameTrace : List (Event (ControlEffects.Frames.Operation daemonPid))
  current : ControlEffects.State daemonPid
  selected : ByteArray
  selecting : (ControlEffects.Frames.machine descriptor frames).Invokes (0, state.control) frameTrace
    (.dispatch descriptor current selected)
  framed : Observes (fun {α} first (operation : ControlEffects.Frames.Operation daemonPid α) result last =>
    semantics.execute (ControlEffects.Frames.invoke operation) first result last) readAt frameTrace dispatchAt
  command : Request
  dispatchTrace : List (Event (ControlEffects.Operation daemonPid))
  dispatching : InvokesWhere (ControlEffects.Operation.Dispatches descriptor current.registrations command)
    (ControlEffects.frame descriptor current selected) dispatchTrace

theorem RequestDispatch.refines (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (descriptor : Fd) (reads : ReadJournalBoundary semantics journal)
    (native : Native semantics (journal descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (request : Request) (encoding : Request.Encoding request)
    (dispatch : RequestDispatch semantics descriptor initial started)
    (silent : ∀ before after, dispatch.quiet before after → journal descriptor after = journal descriptor before)
    (fifo : (journal descriptor dispatch.readAt).IsPrefix (journal descriptor started ++ request.encode.toList)) :
    ∃ origin : ChannelEpoch.FramedCommand request.encode descriptor dispatch.current dispatch.command,
      origin.consumed = request.encode ∧ origin.framer.pending.isEmpty = true ∧ dispatch.command = request ∧
      journal descriptor dispatch.dispatchAt = journal descriptor started ++ request.encode.toList :=
  input_dispatch_refines_request semantics runtime journal descriptor reads native dispatch.quiet silent initial dispatch.state
    started dispatch.before dispatch.readAt dispatch.dispatchAt empty dispatch.history request encoding dispatch.frames
    dispatch.receiveTrace dispatch.receiving dispatch.received dispatch.frameTrace dispatch.current dispatch.selected
    dispatch.selecting dispatch.framed dispatch.command dispatch.dispatchTrace dispatch.dispatching fifo

theorem request_body_reaches_dispatch (clientIO serverIO : MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary clientIO) (serverRuntime : Machine.LoopBoundary serverIO)
    (memory : Memory.Boundary Guard.Client.ProtocolState world clientIO)
    (sent received : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary clientIO sent)
    (client : Guard.Client.Client) (request : Request)
    (clientReads : Channel.ReadFrameBoundary clientIO (sent client.descriptor))
    (before after : world × Guard.Client.ProtocolState) (returned : Guard.Client.Client.CheckedRequest client request)
    (result : Guard.Client.Client.Result) (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary serverIO received)
    (native : Native serverIO (received descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch serverIO descriptor initial started)
    (silent : ∀ before after, dispatch.quiet before after → received descriptor after = received descriptor before)
    (baseline : received descriptor started = sent client.descriptor before.1)
    (fifo : (received descriptor dispatch.readAt).IsPrefix (sent client.descriptor after.1)) :
    dispatch.command = request ∧
      received descriptor dispatch.dispatchAt = sent client.descriptor after.1 ∧
      Nonempty (ChannelEpoch.FramedCommand request.encode descriptor dispatch.current dispatch.command) := by
  obtain ⟨⟨encoding⟩, output⟩ := ChannelEpoch.request_body_emits_request clientIO clientRuntime memory sent writes
    client request clientReads before after returned result success execution
  rw [output, ← baseline] at fifo
  obtain ⟨origin, _, _, exactCommand, input⟩ := dispatch.refines serverIO serverRuntime received descriptor
    reads native initial started empty request encoding silent fifo
  exact ⟨exactCommand, by rw [input, baseline, output], ⟨origin⟩⟩

structure CustodyWrite (semantics : MonadSemantics IO world)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (command : Request) (before : world) where
  response : Response
  readyAt : world
  writtenAt : world
  custodyTrace : List (Event (CustodyEffects.Operation daemonPid))
  responding : InvokesWhere (CustodyEffects.Operation.Sends descriptor response)
    (CustodyEffects.program descriptor inventory command) custodyTrace
  executed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
    semantics.execute (CustodyEffects.invoke operation) first result last) before custodyTrace readyAt
  payload : ByteArray
  sendTrace : List (Event SendEffects.Operation)
  sending : InvokesWhere (SendEffects.Operation.Writes descriptor payload)
    (SendEffects.program descriptor response) sendTrace
  writeTrace : List (Event WriteEffects.Operation)
  offset : Nat
  writing : WriteEffects.Writes descriptor payload 0 writeTrace offset
  observed : Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
    semantics.execute (WriteEffects.invoke operation) first result last) readyAt writeTrace writtenAt

theorem release_transport_exposes_entry (clientIO serverIO : MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary clientIO) (serverRuntime : Machine.LoopBoundary serverIO)
    (memory : Memory.Boundary Guard.Client.ProtocolState world clientIO)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary clientIO clientSent)
    (serverWrites : Channel.WriteJournalBoundary serverIO serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary clientIO (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary clientIO (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary clientIO clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary serverIO serverReceived)
    (native : Native serverIO (serverReceived descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch serverIO descriptor initial started)
    (inputQuiet : ∀ before after, dispatch.quiet before after → serverReceived descriptor after = serverReceived descriptor before)
    (inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1)
    (inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (writer : CustodyWrite serverIO descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (outputBaseline : serverSent descriptor writer.readyAt = clientReceived client.descriptor before.1)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (serverSent descriptor writer.writtenAt)) :
    dispatch.command = .release token ∧ serverSent descriptor writer.writtenAt = clientReceived client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = after.2.settled ∧
      InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
        (CustodyEffects.program descriptor dispatch.current.registrations (.release token)) writer.custodyTrace ∧
      ∃ entry, dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨command, _, _⟩ := request_body_reaches_dispatch clientIO serverIO clientRuntime serverRuntime
    memory clientSent serverReceived writes client
    (.release token) clientReads before after returned (.release false) success execution descriptor reads native
    initial started empty dispatch inputQuiet inputBaseline inputFifo
  have written : Observes (Channel.WriteJournalStep serverSent) writer.readyAt writer.writeTrace writer.writtenAt := by
    have convert : ∀ (first last : world) (trace : List (Event WriteEffects.Operation)),
        Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
          serverIO.execute (WriteEffects.invoke operation) first result last) first trace last →
        Observes (Channel.WriteJournalStep serverSent) first trace last := by
      intro first last trace observed
      induction observed with
      | nil => exact .nil
      | cons step rest ih => exact .cons (serverWrites.native step) ih
    exact convert _ _ _ writer.observed
  obtain ⟨_, accepted, drained, ready, _, settled⟩ := ChannelEpoch.request_body_matches_send clientIO clientRuntime
    memory clientReceived serverSent replyReads client (.release token) clientWrites before after returned (.release false)
    success execution descriptor writer.readyAt writer.writtenAt writer.response writer.payload writer.sendTrace
    writer.sending writer.writeTrace writer.offset writer.writing written outputBaseline outputFifo
  have reply := (Guard.Client.Client.checkReply_release_exact token writer.response.reply false).mp accepted
  have response : writer.response = .release false := by
    cases result : writer.response <;> simp_all [Response.reply]
  have responding : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
      (CustodyEffects.program descriptor dispatch.current.registrations (.release token)) writer.custodyTrace := by
    simpa only [command, response] using writer.responding
  obtain ⟨remaining, trace, released⟩ := CustodyEffects.release_send_retires descriptor
    dispatch.current.registrations token writer.custodyTrace responding
  obtain ⟨entry, lookup, phase, removed, exactTrace⟩ := GroupEffects.release_success_settles_exact_entry
    dispatch.current.registrations remaining token trace released
  exact ⟨command, drained, ready, settled, responding, entry, lookup⟩

theorem release_transport_refines_retirement (clientIO serverIO : MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary clientIO) (serverRuntime : Machine.LoopBoundary serverIO)
    (memory : Memory.Boundary Guard.Client.ProtocolState world clientIO)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary clientIO clientSent)
    (serverWrites : Channel.WriteJournalBoundary serverIO serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary clientIO (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary clientIO (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary clientIO clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary serverIO serverReceived)
    (native : Native serverIO (serverReceived descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch serverIO descriptor initial started)
    (inputQuiet : ∀ before after, dispatch.quiet before after → serverReceived descriptor after = serverReceived descriptor before)
    (inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1)
    (inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (writer : CustodyWrite serverIO descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (outputBaseline : serverSent descriptor writer.readyAt = clientReceived client.descriptor before.1)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (serverSent descriptor writer.writtenAt))
    (names : Ownership.KernelNames) (kernel : world → Ownership.KernelState)
    (pidfd : Ownership.ProjectedNativeBoundary names serverIO kernel)
    (entry : BoundProcessGroup) (lease : Nat)
    (lookup : dispatch.current.registrations.findToken? token = some entry)
    (owned : (kernel dispatch.dispatchAt).pidfds entry.leaderHandle = some lease)
    (reaped : (kernel dispatch.dispatchAt).rootReaped (names.groupOfLease lease) = true)
    (chronological : Ownership.KernelAdvance [] (kernel writer.readyAt) (kernel after.1)) :
    dispatch.command = .release token ∧ serverSent descriptor writer.writtenAt = clientReceived client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = after.2.settled ∧
      ∃ remaining, entry.phase = .confirmed ∧
        dispatch.current.registrations.remove token = .ok (entry, remaining) ∧
        (kernel after.1).rootReaped (names.groupOfLease lease) = true ∧
        (kernel after.1).groupAlive (names.groupOfLease lease) = false ∧ (kernel after.1).leaseRetired lease = true := by
  obtain ⟨command, drained, ready, settled, responding, _⟩ := release_transport_exposes_entry
    clientIO serverIO clientRuntime serverRuntime memory clientSent clientReceived serverSent serverReceived
    writes serverWrites client token clientReads clientWrites replyReads before after returned success execution
    descriptor reads native initial started empty dispatch inputQuiet inputBaseline inputFifo writer outputBaseline outputFifo
  obtain ⟨remaining, phase, removed, root, absent, retired⟩ := Ownership.release_response_io_refines_retirement
    names serverIO kernel pidfd descriptor dispatch.current.registrations token entry lease dispatch.dispatchAt
    writer.readyAt writer.custodyTrace lookup owned reaped responding writer.executed
  exact ⟨command, drained, ready, settled, remaining, phase, removed,
    chronological.reaped _ root, chronological.absent _ root absent, chronological.retired _ retired⟩

end Process.ControlObservation
