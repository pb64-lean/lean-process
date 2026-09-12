module

public import Process.SessionAlignedSource
public import Process.SessionTreeDispatch
public import Process.SessionServerStack
public import Process.SessionTaskOrder
import all Process.SessionEpochStart
import all Process.SessionClientCuts
import all Process.SessionEpochJournal
import all Process.SessionDuplex
import all Process.SessionStreamLaws
import all Process.SessionOrigins
import all Process.SessionServerStack
import all Process.SupervisorSource

public section

namespace Process.SessionNativeSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionClientHistory

private theorem rebase_frame_entry (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (descriptor actual : Fd) (state current : ControlEffects.State daemonPid) (bytes selected : ByteArray)
    (before started : world) (invocation : Nat) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (sameDescriptor : actual = descriptor) (sameState : current = state) (sameBytes : selected = bytes)
    (sameBefore : started = before)
    (entered : tree.entered invocation (ControlEffects.run descriptor state bytes) operation token before calledAt) :
    tree.entered invocation (ControlEffects.run actual current selected) operation token started calledAt := by
  subst actual current selected started
  exact entered

private theorem rebase_writer (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (descriptor actual : Fd) (inventory current : RegistrationInventory daemonPid) (request command : Request)
    (before started : world) (invocation : Nat) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionIterationUnique.CustodyWriter io tree descriptor inventory request invocation before operation token calledAt)
    (writer : SessionWriteCommit.Writer io actual current command started)
    (sameDescriptor : actual = descriptor) (sameInventory : current = inventory) (sameRequest : command = request)
    (sameBefore : started = before) (sameWriter : HEq writer source.writer) :
    InvocationTreeSource.Path io tree CustodyEffects.invoke (CustodyEffects.program actual current command)
      invocation started writer.custodyTrace (.send actual writer.response) source.leaf writer.readyAt ∧
      tree.entered source.leaf ((SendEffects.program actual writer.response).interpret SendEffects.invoke)
        operation token writer.readyAt calledAt := by
  subst actual current command started
  have same : writer = source.writer := eq_of_heq sameWriter
  subst writer
  exact ⟨source.path, source.entered⟩

private theorem rebase_receive (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (descriptor actual : Fd) (state current : ControlEffects.Receive.State daemonPid)
    (before started readAt selectedAt : world) (trace events : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (frames selected : Array ByteArray) (invocation leaf : Nat) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (sameDescriptor : actual = descriptor) (sameState : current = state) (sameBefore : started = before)
    (sameRead : selectedAt = readAt) (sameTrace : events = trace) (sameFrames : selected = frames)
    (path : InvocationTreeSource.Path io tree ControlEffects.Receive.invoke (ControlEffects.Receive.program descriptor state)
      invocation before trace (.frames descriptor state.control frames) leaf readAt)
    (entered : tree.entered leaf (ControlEffects.Frames.run descriptor state.control frames 0) operation token readAt calledAt) :
    InvocationTreeSource.Path io tree ControlEffects.Receive.invoke (ControlEffects.Receive.program actual current)
      invocation started events (.frames actual current.control selected) leaf selectedAt ∧
      tree.entered leaf (ControlEffects.Frames.run actual current.control selected 0) operation token selectedAt calledAt := by
  subst actual current started selectedAt events selected
  exact ⟨path, entered⟩

structure Selection (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (initial : SupervisorState) (started : world)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (context : SessionEpochStart.Context (io .server) initial.daemonPid)
    (clientSent clientReceived : Fd → world → List UInt8) (client : Guard.Client.Client)
    (before after : world × Guard.Client.ProtocolState) where
  alignment : SessionAlignedSource.Alignment io view process clientEndpoint serverEndpoint native context
    clientSent clientReceived client before after
  operation : RawOperation (SysResult USize)
  token : Nat
  calledAt : world
  began : native.began operation token calledAt
  bounded : scope.positions.index token ≤ scope.journal.count
  receiver : SessionServerStack.JournalReceiver (io .server) initial started scope.journal
    (scope.positions.index token) operation calledAt
  sourceView : SupervisorSource.inputView receiver.current =
    ⟨initial.daemonPid, context.descriptor, alignment.exchange.dispatch.state⟩
  sourceBefore : alignment.exchange.dispatch.before = receiver.enteredAt
  writeToken : alignment.exchange.writeToken = token
  writeCall : alignment.exchange.writer.calledAt = calledAt
  writeOperation : operation = .write .server alignment.exchange.descriptor alignment.exchange.writer.payload
    (USize.ofNat alignment.exchange.writer.offset) (USize.ofNat alignment.exchange.writer.count)
  calledBeforeEnd : context.position calledAt ≤ context.last
  receiveInvocation : Nat
  receiveEntered : scope.tree.entered receiveInvocation
    (SessionScript.receiveScript receiver.current.controlFd
      ⟨⟨receiver.current.heartbeat, receiver.current.registrations⟩, receiver.current.framer⟩).interpret
    operation token receiver.enteredAt calledAt
  canonicalCurrent : alignment.exchange.dispatch.current = alignment.exchange.dispatch.state.control
  atRead : alignment.exchange.dispatch.dispatchAt = alignment.exchange.dispatch.readAt
  frameInvocation : Nat
  frameEntered : scope.tree.entered frameInvocation
    (ControlEffects.run alignment.exchange.descriptor alignment.exchange.dispatch.current alignment.exchange.dispatch.selected)
    operation token alignment.exchange.dispatch.dispatchAt calledAt
  custodyEntered : scope.tree.entered (scope.tree.left frameInvocation)
    ((CustodyEffects.program alignment.exchange.descriptor alignment.exchange.dispatch.current.registrations
      alignment.exchange.dispatch.command).interpret CustodyEffects.invoke)
    operation token alignment.exchange.dispatch.dispatchAt calledAt
  custodyLeaf : Nat
  custodyPath : InvocationTreeSource.Path (io .server) scope.tree CustodyEffects.invoke
    (CustodyEffects.program alignment.exchange.descriptor alignment.exchange.dispatch.current.registrations alignment.exchange.dispatch.command)
    (scope.tree.left frameInvocation) alignment.exchange.dispatch.dispatchAt alignment.exchange.writer.custodyTrace
    (.send alignment.exchange.descriptor alignment.exchange.writer.response) custodyLeaf alignment.exchange.writer.readyAt
  sendEntered : scope.tree.entered custodyLeaf
    ((SendEffects.program alignment.exchange.descriptor alignment.exchange.writer.response).interpret SendEffects.invoke)
    operation token alignment.exchange.writer.readyAt calledAt
  receiveAncestry : SessionServerStack.ConsumeAncestry (io .server) scope.tree
    (scope.journal.entry (scope.positions.index token)).state receiver.current
    (scope.activations.invocation (scope.positions.index token)) receiveInvocation
    (scope.journal.entry (scope.positions.index token)).before receiver.enteredAt
  framesInvocation : Nat
  framesEntered : scope.tree.entered framesInvocation
    (ControlEffects.Frames.run alignment.exchange.descriptor alignment.exchange.dispatch.state.control alignment.exchange.dispatch.frames 0)
    operation token alignment.exchange.dispatch.readAt calledAt
  receivePath : InvocationTreeSource.Path (io .server) scope.tree ControlEffects.Receive.invoke
    (ControlEffects.Receive.program alignment.exchange.descriptor alignment.exchange.dispatch.state)
    receiveInvocation alignment.exchange.dispatch.before alignment.exchange.dispatch.receiveTrace
    (.frames alignment.exchange.descriptor alignment.exchange.dispatch.state.control alignment.exchange.dispatch.frames)
    framesInvocation alignment.exchange.dispatch.readAt
  frameSource : frameInvocation = scope.tree.left (scope.tree.left framesInvocation)
  firstFrame : alignment.exchange.dispatch.frames[0]? = some alignment.exchange.dispatch.selected
  frameBound : alignment.exchange.dispatch.frames.size ≤ 1

/-- The current exchange is selected from the actual native journal and source
call stack. Its writer, source dispatch, and epoch baselines are derived. -/
theorem native_history_has_aligned_exchange (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (initial : SupervisorState) (started : world)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (context : SessionEpochStart.Context (io .server) initial.daemonPid)
    (rootDescriptor : context.descriptor = initial.controlFd)
    (rootState : context.initial = ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩)
    (rootStarted : context.started = started)
    (rootQuiet : context.quiet = SupervisorSource.Ambient (io .server))
    (positions : ∀ state, context.position state = timeline.position state)
    (clientSent clientReceived : Fd → world → List UInt8) (client : Guard.Client.Client)
    (before after : world × Guard.Client.ProtocolState)
    (clientSentObserved : ∀ state, clientSent client.descriptor state = context.clientSent (context.position state))
    (clientReceivedObserved : ∀ state, clientReceived client.descriptor state = context.clientReceived (context.position state))
    (atEnd : context.position after.1 = context.last)
    (prior : List Packet) (current : Packet) (packets : context.client = prior ++ [current])
    (notPing : current.request ≠ .ping)
    (priorSource : SessionClientCuts.Packets context.clientSent context.clientReceived context.first prior (context.position before.1))
    (serverSentObserved : ∀ state, context.sent context.descriptor state = view.sent serverEndpoint state)
    (tasks : SessionTaskOrder.NativeTasks Guard.Client.ProtocolState world io view process clientEndpoint serverEndpoint native timeline.position)
    (serverTask : Nat) (taskScope : SessionTaskOrder.SourceScope io view process clientEndpoint serverEndpoint native timeline.position tasks client serverTask) :
    Nonempty (Selection io view process clientEndpoint serverEndpoint native initial started entry scope context
      clientSent clientReceived client before after) := by
  have allJournals := context.source.journals context.clientSent context.clientReceived context.first context.last context.client
  have clientInput : context.clientReceived context.last = replyBytes context.client := by
    rw [allJournals.2, context.clientReceivedEmpty, List.nil_append]
  have responseNonempty : replyBytes context.client ≠ [] := by
    rw [packets, replyBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    intro empty
    have lastEmpty := (List.append_eq_nil_iff.mp empty).2
    exact SessionStreamLaws.responseCode.nonempty current.bytes ⟨current.reply, current.parsed⟩ lastEmpty
  have serverAt : ∀ state, context.sent context.descriptor state = (timeline.journals (context.position state)).sent .server := by
    intro state
    rw [serverSentObserved, positions]
    have same := congrArg Journals.serverSent (timeline.agrees state)
    exact same
  have inputFifo : (replyBytes context.client).IsPrefix ((timeline.journals context.last).sent .server) := by
    have fifo := context.outputFifo after.1
    rw [atEnd, clientInput, serverAt, atEnd] at fifo
    exact fifo
  have finalNonempty : (timeline.journals context.last).sent .server ≠ [] := by
    intro empty
    rw [empty] at inputFifo
    exact responseNonempty (List.eq_nil_of_prefix_nil inputFifo)
  have initialEmpty : (timeline.journals (context.position context.started)).sent .server = [] :=
    (serverAt context.started).symm.trans context.sentEmpty
  have startBefore : context.position context.started ≤ context.last := by
    by_cases ordered : context.position context.started ≤ context.last
    · exact ordered
    · have preceding := (timeline.monotone io view process clientEndpoint serverEndpoint native auxiliary context.last
        (context.position context.started) (by omega) .server).1
      rw [initialEmpty] at preceding
      exact False.elim (finalNonempty (List.eq_nil_of_prefix_nil preceding))
  obtain ⟨index, descriptor, payload, offset, count, token, written, commitBefore, commitAfter,
      lower, upper, selected, committed, atBefore, atAfter, unchanged⟩ :=
    timeline.last_outgoing_commit io view process clientEndpoint serverEndpoint native auxiliary
      (context.position context.started) context.last startBefore .server (by rw [initialEmpty]; exact finalNonempty)
  obtain ⟨calledAt, began, during⟩ := native.commit_origin committed
  have calledBeforeEnd : context.position calledAt ≤ context.last := by
    have ordered := timeline.during_ordered during
    rw [atBefore] at ordered
    rw [positions]
    omega
  have outputFifo : (replyBytes context.client).IsPrefix (view.sent serverEndpoint commitAfter) := by
    have same := congrArg Journals.serverSent (timeline.agrees commitAfter)
    change view.sent serverEndpoint commitAfter = (timeline.journals (timeline.position commitAfter)).sent .server at same
    rw [same, atAfter, ← unchanged]
    exact inputFifo
  have writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint calledAt := by
    have quiet := SessionTaskOrder.pending_call_preserves_outgoing io view process clientEndpoint serverEndpoint native auxiliary timeline
      tasks client serverTask taskScope (.write .server descriptor payload offset count) token calledAt (.ok written) commitBefore commitAfter began committed
    exact quiet
  obtain ⟨bounded, ⟨receiver⟩⟩ := SessionServerStack.native_call_has_tree_receiver io view process clientEndpoint serverEndpoint native entry initial started
    scope (.write .server descriptor payload offset count) token calledAt rfl began
  obtain ⟨sourceTrace, reached, sourceObserved⟩ := scope.journal.prefix (io .server) superviseMachine superviseInvoke initial started
    (scope.positions.index token) bounded
  have invoked : superviseMachine.Invokes initial sourceTrace (.step (scope.journal.entry (scope.positions.index token)).state) := by
    simpa only [List.append_nil] using reached.invokes (.here : Invokes
      (superviseMachine.step (scope.journal.entry (scope.positions.index token)).state) []
      (.step (scope.journal.entry (scope.positions.index token)).state))
  have actualOrigin := SessionServerCursor.loop_receive_has_input_history (io .server) initial _ receiver.current started
    _ receiver.enteredAt sourceTrace invoked sourceObserved receiver.consumed
  obtain ⟨state, sourceView, history⟩ := actualOrigin
  change ControlEffects.Receive.State initial.daemonPid at state
  change SupervisorSource.inputView receiver.current = ⟨initial.daemonPid, initial.controlFd, state⟩ at sourceView
  have source := receiver.source
  change SessionOrigins.RawInvokes (io .server)
    (SessionScript.receiveScript (SupervisorSource.inputView receiver.current).2.1 (SupervisorSource.inputView receiver.current).2.2)
    (.write .server descriptor payload offset count) receiver.enteredAt calledAt at source
  rw [sourceView] at source
  let receivedAt := receiver.enteredAt
  have actualHistory : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state receivedAt := by
    simpa only [rootDescriptor, rootState, rootStarted, rootQuiet, SupervisorSource.inputView, receivedAt] using history
  have actualSource : SessionOrigins.RawInvokes (io .server) (Process.SessionScript.receiveScript context.descriptor state)
      (.write .server descriptor payload offset count) receivedAt calledAt := by
    rw [rootDescriptor]
    exact source
  have actualEntered : scope.tree.entered receiver.invocation (SessionScript.receiveScript context.descriptor state).interpret
      (.write .server descriptor payload offset count) token receivedAt calledAt := by
    have entered := receiver.entered
    change scope.tree.entered receiver.invocation
      (SessionScript.receiveScript (SupervisorSource.inputView receiver.current).2.1
        (SupervisorSource.inputView receiver.current).2.2).interpret _ token receivedAt calledAt at entered
    rw [sourceView] at entered
    rw [rootDescriptor]
    exact entered
  obtain ⟨custody⟩ := SessionTreeDispatch.non_ping_write_has_dispatch io view process clientEndpoint serverEndpoint native
    scope.tree scope.loops entry scope.treeCalls context state receiver.invocation receivedAt calledAt actualHistory
    descriptor payload offset count token actualEntered prior current packets notPing calledBeforeEnd
    serverSentObserved (.ok written) commitBefore commitAfter writeQuiet committed outputFifo
  have exactCommit : native.committed (.write .server context.descriptor custody.source.writer.payload (USize.ofNat custody.source.writer.offset)
      (USize.ofNat custody.source.writer.count)) token (.ok written) commitBefore commitAfter := (eq_of_heq custody.source.same) ▸ committed
  have representable : custody.source.writer.offset < USize.size := by
    have bound := (Channel.write_invocation_prefix context.descriptor context.descriptor custody.source.writer.payload custody.source.writer.payload
      0 custody.source.writer.offset custody.source.writer.count custody.source.writer.writeTrace custody.source.writer.writing).2.2.2.1
    exact Nat.lt_of_lt_of_le bound (SendEffects.written_buffer_bounded context.descriptor custody.source.writer.response
      custody.source.writer.payload custody.source.writer.sendTrace custody.source.writer.sending)
  have clientInputExact : clientReceived client.descriptor after.1 = replyBytes context.client := by
    rw [clientReceivedObserved, atEnd, clientInput]
  obtain ⟨alignment, sameState, sameBefore, sameCalled, sameToken, samePayload, sameOffset, sameCount,
      sameCurrent, sameCommand, sameDispatchAt, sameWriter, sameSelected, sameReadAt, sameTrace, sameResponse, sameReadyAt,
      sameFrames, sameReceiveTrace⟩ :=
    SessionAlignedSource.aligned_exchange io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after
    clientSentObserved clientReceivedObserved atEnd prior current packets priorSource custody.dispatch custody.quiet custody.source.writer custody.ordered
    serverSentObserved token (.ok written) commitBefore commitAfter representable
    (by rw [custody.source.called]; exact writeQuiet) exactCommit (by rw [clientInputExact]; exact outputFifo)
  refine ⟨⟨alignment, .write .server descriptor payload offset count, token, calledAt, began, bounded, receiver.toJournalReceiver,
    ?_, sameBefore.trans custody.beforeEq, sameToken, sameCalled.trans custody.source.called,
    ?_, calledBeforeEnd, receiver.invocation, receiver.entered, ?_, ?_, custody.frameInvocation, ?_, ?_, custody.source.leaf, ?_, ?_,
    receiver.ancestry, custody.framesInvocation, ?_, ?_, custody.frameSource, ?_, ?_⟩⟩
  · simpa only [rootDescriptor, sameState, custody.stateEq, SupervisorSource.inputView] using sourceView
  · simpa only [alignment.descriptor, samePayload, sameOffset, sameCount] using eq_of_heq custody.source.same
  · rw [sameCurrent, sameState, custody.stateEq]
    exact custody.current
  · rw [sameDispatchAt, sameReadAt]
    exact custody.atRead
  · exact rebase_frame_entry (io .server) scope.tree _ _ _ _ _ _ _ _ _ _ _ _
      alignment.descriptor sameCurrent sameSelected sameDispatchAt custody.frameEntered
  · have sameProgram : CustodyEffects.program alignment.exchange.descriptor alignment.exchange.dispatch.current.registrations
        alignment.exchange.dispatch.command =
        CustodyEffects.program context.descriptor custody.dispatch.current.registrations custody.dispatch.command := by
      congr 1 <;> first | exact alignment.descriptor | exact congrArg ControlEffects.State.registrations sameCurrent | exact sameCommand
    rw [sameProgram, sameDispatchAt]
    exact custody.custodyEntered
  · exact (rebase_writer (io .server) scope.tree _ _ _ _ _ _ _ _ _ _ _ _ custody.source alignment.exchange.writer
      alignment.descriptor (congrArg ControlEffects.State.registrations sameCurrent) sameCommand sameDispatchAt sameWriter).1
  · exact (rebase_writer (io .server) scope.tree _ _ _ _ _ _ _ _ _ _ _ _ custody.source alignment.exchange.writer
      alignment.descriptor (congrArg ControlEffects.State.registrations sameCurrent) sameCommand sameDispatchAt sameWriter).2
  · exact (rebase_receive (io .server) scope.tree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      alignment.descriptor (sameState.trans custody.stateEq) (sameBefore.trans custody.beforeEq)
      sameReadAt sameReceiveTrace sameFrames custody.receivePath custody.framesEntered).2
  · exact (rebase_receive (io .server) scope.tree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      alignment.descriptor (sameState.trans custody.stateEq) (sameBefore.trans custody.beforeEq)
      sameReadAt sameReceiveTrace sameFrames custody.receivePath custody.framesEntered).1
  · simpa only [sameFrames, sameSelected] using custody.firstFrame
  · simpa only [sameFrames] using custody.frameBound

end Process.SessionNativeSource
