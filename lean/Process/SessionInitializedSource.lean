module

public import Process.SessionBodySource
public import Process.SessionChannelContext
public import Process.SessionNativeSource
public import Process.SessionPositionBounds
import all Process.SessionChannelContext
import all Process.SessionAlignedSource
import all Process.SessionEpochStart
import all Process.SessionDuplex
import all Process.SessionSource
import all Process.SupervisorSource

public section

namespace Process.SessionInitializedSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex
open Process.Guard.Client Process.Guard.Client.Client Process.SourceHistory Process.SessionSource

/-- Individual client IO and private-cell history contracts. The journal records
successful, failed, and active source sections without asserting their state. -/
structure ClientBasis (io : MonadSemantics IO world) (client : Client)
    (view : DuplexView world) (endpoint : Nat) where
  partialIO : PrefixSemantics IO io
  runtime : Machine.LoopBoundary io
  partialRuntime : Machine.PrefixLoopBoundary io partialIO
  memory : Memory.Boundary ProtocolState world io
  allocation : Memory.AllocationBoundary ProtocolState world io memory
  partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO
  exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic
  failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions
  interference : world → world → Prop
  scope : MutexSourceScope ProtocolState world (ClientOperation client) ClientOperation.invoke
  histories : SourcePrefixBoundary ProtocolState world (ClientOperation client) io memory exceptions partialMemory.atomic
    ClientOperation.invoke interference scope
  sent : Fd → world → List UInt8
  received : Fd → world → List UInt8
  writes : Channel.WriteJournalBoundary io sent
  reads : Channel.ReadJournalBoundary io received
  writeFrames : Channel.WriteFrameBoundary io (received client.descriptor)
  readFrames : Channel.ReadFrameBoundary io (sent client.descriptor)
  sentObserved : ∀ state, sent client.descriptor state = view.sent endpoint state
  receivedObserved : ∀ state, received client.descriptor state = view.received endpoint state

/-- A checked exchange together with its actual initialized server ancestry. -/
structure Exchange (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (initial : SupervisorState) (started : world) (client : Client)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (before after : world × ProtocolState) where
  source : CommittedReleaseSource.AlignedExchange io view process clientEndpoint serverEndpoint native
    clientSent clientReceived serverSent serverReceived client before after initial.daemonPid
  descriptor : source.descriptor = initial.controlFd
  quiet : source.dispatch.quiet = SupervisorSource.Ambient (io .server)
  earlier : ChannelEpoch.InputHistory (io .server) source.descriptor (SupervisorSource.Ambient (io .server))
    ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩ started source.initial source.started

structure SelectedExchange (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (initial : SupervisorState) (started : world)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (position : world → Nat)
    (client : Client) (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (before after : world × ProtocolState)
    extends Exchange io view process clientEndpoint serverEndpoint native initial started client
      clientSent clientReceived serverSent serverReceived before after where
  operation : RawOperation (SysResult USize)
  token : Nat
  calledAt : world
  began : native.began operation token calledAt
  bounded : scope.positions.index token ≤ scope.journal.count
  receiver : SessionServerStack.JournalReceiver (io .server) initial started scope.journal
    (scope.positions.index token) operation calledAt
  sourceView : SupervisorSource.inputView receiver.current =
    ⟨initial.daemonPid, source.descriptor, source.dispatch.state⟩
  sourceBefore : source.dispatch.before = receiver.enteredAt
  writeToken : source.writeToken = token
  writeCall : source.writer.calledAt = calledAt
  writeOperation : operation = .write .server source.descriptor source.writer.payload
    (USize.ofNat source.writer.offset) (USize.ofNat source.writer.count)
  requestBeforeDispatch : position before.1 < position source.dispatch.dispatchAt
  responseBeforeReturn : position source.writer.readyAt < position after.1
  calledBeforeReturn : position calledAt ≤ position after.1
  receiveInvocation : Nat
  receiveEntered : scope.tree.entered receiveInvocation
    (SessionScript.receiveScript receiver.current.controlFd
      ⟨⟨receiver.current.heartbeat, receiver.current.registrations⟩, receiver.current.framer⟩).interpret
    operation token receiver.enteredAt calledAt
  canonicalCurrent : source.dispatch.current = source.dispatch.state.control
  atRead : source.dispatch.dispatchAt = source.dispatch.readAt
  frameInvocation : Nat
  frameEntered : scope.tree.entered frameInvocation
    (ControlEffects.run source.descriptor source.dispatch.current source.dispatch.selected)
    operation token source.dispatch.dispatchAt calledAt
  custodyEntered : scope.tree.entered (scope.tree.left frameInvocation)
    ((CustodyEffects.program source.descriptor source.dispatch.current.registrations source.dispatch.command).interpret CustodyEffects.invoke)
    operation token source.dispatch.dispatchAt calledAt
  custodyLeaf : Nat
  custodyPath : InvocationTreeSource.Path (io .server) scope.tree CustodyEffects.invoke
    (CustodyEffects.program source.descriptor source.dispatch.current.registrations source.dispatch.command)
    (scope.tree.left frameInvocation) source.dispatch.dispatchAt source.writer.custodyTrace
    (.send source.descriptor source.writer.response) custodyLeaf source.writer.readyAt
  sendEntered : scope.tree.entered custodyLeaf
    ((SendEffects.program source.descriptor source.writer.response).interpret SendEffects.invoke)
    operation token source.writer.readyAt calledAt
  receiveAncestry : SessionServerStack.ConsumeAncestry (io .server) scope.tree
    (scope.journal.entry (scope.positions.index token)).state receiver.current
    (scope.activations.invocation (scope.positions.index token)) receiveInvocation
    (scope.journal.entry (scope.positions.index token)).before receiver.enteredAt
  framesInvocation : Nat
  framesEntered : scope.tree.entered framesInvocation
    (ControlEffects.Frames.run source.descriptor source.dispatch.state.control source.dispatch.frames 0)
    operation token source.dispatch.readAt calledAt
  receivePath : InvocationTreeSource.Path (io .server) scope.tree ControlEffects.Receive.invoke
    (ControlEffects.Receive.program source.descriptor source.dispatch.state)
    receiveInvocation source.dispatch.before source.dispatch.receiveTrace
    (.frames source.descriptor source.dispatch.state.control source.dispatch.frames) framesInvocation source.dispatch.readAt
  frameSource : frameInvocation = scope.tree.left (scope.tree.left framesInvocation)
  firstFrame : source.dispatch.frames[0]? = some source.dispatch.selected
  frameBound : source.dispatch.frames.size ≤ 1

def SelectedExchange.custodyWriter (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (initial : SupervisorState) (started : world)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (position : world → Nat) (client : Client)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (before after : world × ProtocolState)
    (selected : SelectedExchange io view process clientEndpoint serverEndpoint native initial started entry scope position client
      clientSent clientReceived serverSent serverReceived before after) :
    SessionIterationUnique.CustodyWriter (io .server) scope.tree selected.source.descriptor
      selected.source.dispatch.current.registrations selected.source.dispatch.command
      (scope.tree.left selected.frameInvocation) selected.source.dispatch.dispatchAt selected.operation selected.token selected.calledAt where
  writer := selected.source.writer
  leaf := selected.custodyLeaf
  path := selected.custodyPath
  entered := selected.sendEntered
  called := selected.writeCall
  same := heq_of_eq selected.writeOperation

structure ContextualExchange (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (initial : SupervisorState) (started : world)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (position : world → Nat) (client : Client)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (before after : world × ProtocolState)
    extends SelectedExchange io view process clientEndpoint serverEndpoint native initial started entry scope position client
      clientSent clientReceived serverSent serverReceived before after where
  context : SessionEpochStart.Context (io .server) initial.daemonPid
  contextDescriptor : context.descriptor = initial.controlFd
  contextInitial : context.initial = ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩
  contextStarted : context.started = started
  contextQuiet : context.quiet = SupervisorSource.Ambient (io .server)
  contextSent : context.sent = serverSent
  contextReceived : context.received = serverReceived
  contextPosition : context.position = position
  clientSentObserved : ∀ state, clientSent client.descriptor state = context.clientSent (context.position state)
  clientReceivedObserved : ∀ state, clientReceived client.descriptor state = context.clientReceived (context.position state)
  prior : List SessionClientHistory.Packet
  current : SessionClientHistory.Packet
  packets : context.client = prior ++ [current]
  priorSource : SessionClientCuts.Packets context.clientSent context.clientReceived context.first prior (context.position before.1)
  atEnd : context.position after.1 = context.last
  nativeSource : SessionNativeSource.Selection io view process clientEndpoint serverEndpoint native initial started entry scope context
    clientSent clientReceived client before after
  sameSource : HEq nativeSource.alignment.exchange source
  nativeDispatchAt : nativeSource.alignment.exchange.dispatch.dispatchAt = source.dispatch.dispatchAt
  nativeReadyAt : nativeSource.alignment.exchange.writer.readyAt = source.writer.readyAt
  nativeState : nativeSource.alignment.exchange.dispatch.state = source.dispatch.state
  nativeBefore : nativeSource.alignment.exchange.dispatch.before = source.dispatch.before

private theorem request_order (io : Side → MonadSemantics IO world)
    (context : SessionEpochStart.Context (io .server) daemonPid) (client : Client)
    (basis : ClientBasis (io .client) client view endpoint)
    (before after : world × ProtocolState) (request : Request) (returned : CheckedRequest client request)
    (result : Result) (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request basis.memory.atomic before returned after)
    (descriptor : Fd) (same : descriptor = context.descriptor)
    (initial : ControlEffects.Receive.State daemonPid) (started : world) (empty : initial.framer = Framer.empty)
    (dispatch : ControlObservation.RequestDispatch (io .server) descriptor initial started)
    (silent : ∀ first last, dispatch.quiet first last → context.received descriptor last = context.received descriptor first)
    (baseline : context.received descriptor started = basis.sent client.descriptor before.1)
    (fifo : (context.received descriptor dispatch.readAt).IsPrefix (basis.sent client.descriptor after.1))
    (observed : ∀ state, basis.sent client.descriptor state = context.clientSent (context.position state)) :
    context.position before.1 < context.position dispatch.dispatchAt := by
  subst descriptor
  exact SessionPositionBounds.request_body_precedes_dispatch io basis.runtime basis.memory context basis.sent basis.writes
    client request basis.readFrames before after returned result success execution initial started empty dispatch silent baseline fifo observed

/-- A completed original request body determines its response writer and both
epoch boundaries from initialized source histories and native socket events. -/
theorem initialized_body_has_exchange (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (initial : SupervisorState) (server : SessionChannelContext.Basis io view clientEndpoint serverEndpoint initial)
    (started : world) (empty : initial.framer = Framer.empty)
    (serverSentEmpty : view.sent serverEndpoint started = [])
    (serverReceivedEmpty : view.received serverEndpoint started = [])
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (serverScope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (client : Client) (basis : ClientBasis (io .client) client view clientEndpoint)
    (descriptor : Fd) (allocated initialized : world)
    (created : (io .client).execute (Client.ofDescriptor descriptor) allocated client initialized)
    (clientSentEmpty : view.sent clientEndpoint initialized = [])
    (clientReceivedEmpty : view.received clientEndpoint initialized = [])
    (fresh : (timeline.journals 0).Fifo)
    (ambient : ∀ before after, basis.interference before after → timeline.position before ≤ timeline.position after ∧
      basis.sent client.descriptor after = basis.sent client.descriptor before ∧
      basis.received client.descriptor after = basis.received client.descriptor before)
    (before after : world × ProtocolState)
    (covered : client.ProtocolCell (fun mutex => basis.scope.covers mutex initialized before.1))
    (contents : client.ProtocolCell (fun mutex => basis.memory.contents mutex before.1 before.2))
    (request : Request) (notPing : request ≠ .ping)
    (returned : CheckedRequest client request) (result : Result) (success : returned.val = .ok result)
    (executed : client.ExecutesRequestBody request basis.memory.atomic before returned after)
    (tasks : SessionTaskOrder.NativeTasks ProtocolState world io view process clientEndpoint serverEndpoint native timeline.position)
    (serverTask : Nat)
    (taskScope : SessionTaskOrder.SourceScope io view process clientEndpoint serverEndpoint native timeline.position tasks client serverTask) :
    Nonempty (ContextualExchange io view process clientEndpoint serverEndpoint native initial started entry serverScope timeline.position client
      basis.sent basis.received server.sent server.received before after) := by
  have sentObserved : ∀ state, basis.sent client.descriptor state = (timeline.journals (timeline.position state)).clientSent := by
    intro state
    exact (basis.sentObserved state).trans (congrArg Journals.clientSent (timeline.agrees state))
  have receivedObserved : ∀ state, basis.received client.descriptor state = (timeline.journals (timeline.position state)).clientReceived := by
    intro state
    exact (basis.receivedObserved state).trans (congrArg Journals.clientReceived (timeline.agrees state))
  obtain ⟨prior, current, sameRequest, priorSource, source⟩ := SessionBodySource.initialized_body_has_packets
    (io .client) basis.partialIO basis.runtime basis.partialRuntime basis.memory basis.allocation basis.partialMemory
    basis.exceptions basis.failures client descriptor allocated initialized created basis.interference basis.scope basis.histories
    before after covered contents request returned (success ▸ .success result) executed basis.sent basis.received basis.writes basis.reads
    basis.writeFrames basis.readFrames timeline.position (fun index => (timeline.journals index).clientSent)
    (fun index => (timeline.journals index).clientReceived) sentObserved receivedObserved
    (fun _ _ _ _ actual => timeline.completed_ordered actual) ambient
  let context := SessionChannelContext.from_source io view process clientEndpoint serverEndpoint native auxiliary timeline
    initial server started initialized after.1 empty serverSentEmpty serverReceivedEmpty clientSentEmpty clientReceivedEmpty
    fresh (prior ++ [current]) source
  obtain ⟨selected⟩ := SessionNativeSource.native_history_has_aligned_exchange io view process clientEndpoint serverEndpoint
    native auxiliary timeline initial started entry serverScope context rfl rfl rfl rfl (fun _ => rfl)
    basis.sent basis.received client before after sentObserved receivedObserved rfl prior current rfl
    (sameRequest ▸ notPing) priorSource server.sentObserved tasks serverTask taskScope
  have requestOrder := request_order io context client basis before after request returned result success executed
    selected.alignment.exchange.descriptor selected.alignment.descriptor
    selected.alignment.exchange.initial selected.alignment.exchange.started selected.alignment.exchange.empty
    selected.alignment.exchange.dispatch selected.alignment.exchange.inputQuiet
    selected.alignment.exchange.inputBaseline selected.alignment.exchange.inputFifo sentObserved
  have responseOrder := SessionPositionBounds.writer_precedes_client_return (io .server) context before.1 after.1
    selected.alignment.exchange.writer.readyAt prior current rfl priorSource rfl (by
      change server.sent initial.controlFd _ = _
      rw [server.sentObserved]
      exact selected.alignment.exchange.outputBaseline.trans (receivedObserved _))
  exact ⟨{
    source := selected.alignment.exchange, descriptor := selected.alignment.descriptor,
    quiet := selected.alignment.quiet, earlier := selected.alignment.earlier,
    operation := selected.operation, token := selected.token, calledAt := selected.calledAt,
    began := selected.began, bounded := selected.bounded, receiver := selected.receiver,
    sourceView := by simpa only [selected.alignment.descriptor] using selected.sourceView,
    sourceBefore := selected.sourceBefore, writeToken := selected.writeToken,
    writeCall := selected.writeCall, writeOperation := selected.writeOperation,
    requestBeforeDispatch := requestOrder,
    responseBeforeReturn := responseOrder,
    calledBeforeReturn := selected.calledBeforeEnd,
    receiveInvocation := selected.receiveInvocation, receiveEntered := selected.receiveEntered,
    canonicalCurrent := selected.canonicalCurrent, atRead := selected.atRead,
    frameInvocation := selected.frameInvocation, frameEntered := selected.frameEntered,
    custodyEntered := selected.custodyEntered, custodyLeaf := selected.custodyLeaf,
    custodyPath := selected.custodyPath, sendEntered := selected.sendEntered,
    receiveAncestry := selected.receiveAncestry, framesInvocation := selected.framesInvocation,
    framesEntered := selected.framesEntered, receivePath := selected.receivePath,
    frameSource := selected.frameSource, firstFrame := selected.firstFrame, frameBound := selected.frameBound,
    context, contextDescriptor := rfl, contextInitial := rfl, contextStarted := rfl, contextQuiet := rfl,
    contextSent := rfl, contextReceived := rfl, contextPosition := rfl,
    clientSentObserved := sentObserved, clientReceivedObserved := receivedObserved,
    prior, current, packets := rfl, priorSource, atEnd := rfl, nativeSource := selected, sameSource := HEq.rfl,
    nativeDispatchAt := rfl, nativeReadyAt := rfl, nativeState := rfl, nativeBefore := rfl }⟩

end Process.SessionInitializedSource
