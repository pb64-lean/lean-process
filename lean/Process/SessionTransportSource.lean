module

public import Process.SessionInitializedSource
public import Process.GateTransportSource
import all Process.Guard.Client

public section

namespace Process.SessionTransportSource

open Process.Effect Process.Settlement Process.SessionDuplex Process.SessionSource Process.SourceHistory
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

/-- Source-use and private-cell primitives supplement the transport's existing
native byte and mutex interpretations. -/
structure ClientSource (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) where
  partialIO : PrefixSemantics IO (io .client)
  partialRuntime : Machine.PrefixLoopBoundary (io .client) partialIO
  allocation : Memory.AllocationBoundary ProtocolState ResourceState (io .client) transport.memory
  partialMemory : Memory.PrefixBoundary ProtocolState ResourceState (io .client) transport.memory partialIO
  exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) transport.memory.atomic
  failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) transport.memory.atomic partialMemory.atomic exceptions
  interference : ResourceState → ResourceState → Prop
  scope : MutexSourceScope ProtocolState ResourceState (ClientOperation client) ClientOperation.invoke
  histories : SourcePrefixBoundary ProtocolState ResourceState (ClientOperation client) (io .client)
    transport.memory exceptions partialMemory.atomic ClientOperation.invoke interference scope
  sentObserved : ∀ state, transport.clientSent client.descriptor state = transport.view.sent transport.clientEndpoint state
  receivedObserved : ∀ state, transport.clientReceived client.descriptor state = transport.view.received transport.clientEndpoint state

def ClientSource.basis (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (source : ClientSource io client transport) :
    SessionInitializedSource.ClientBasis (io .client) client transport.view transport.clientEndpoint where
  partialIO := source.partialIO
  runtime := transport.clientRuntime
  partialRuntime := source.partialRuntime
  memory := transport.memory
  allocation := source.allocation
  partialMemory := source.partialMemory
  exceptions := source.exceptions
  failures := source.failures
  interference := source.interference
  scope := source.scope
  histories := source.histories
  sent := transport.clientSent
  received := transport.clientReceived
  writes := transport.writes
  reads := transport.replyReads
  writeFrames := transport.clientWrites
  readFrames := transport.clientReads
  sentObserved := source.sentObserved
  receivedObserved := source.receivedObserved

structure ServerSource (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (initial : SupervisorState) where
  outputNative : SessionServerOutput.SilentNative (io .server) (transport.serverSent initial.controlFd)
  ambient : SupervisorSource.AmbientNative transport.base (io .server) transport.errors
    (Journals.observe transport.view transport.clientEndpoint transport.serverEndpoint)
  sentObserved : ∀ state, transport.serverSent initial.controlFd state = transport.view.sent transport.serverEndpoint state
  receivedObserved : ∀ state, transport.serverReceived initial.controlFd state = transport.view.received transport.serverEndpoint state

def ServerSource.basis (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (initial : SupervisorState)
    (source : ServerSource io client transport initial) :
    SessionChannelContext.Basis io transport.view transport.clientEndpoint transport.serverEndpoint initial where
  base := transport.base
  lifted := transport.lifted
  runtime := transport.serverRuntime
  errors := transport.errors
  sent := transport.serverSent
  received := transport.serverReceived
  writes := transport.serverWrites
  reads := transport.reads
  outputNative := source.outputNative
  inputNative := transport.native initial.controlFd
  ambient := source.ambient
  sentObserved := source.sentObserved
  receivedObserved := source.receivedObserved

/-- One captured control channel, its actual source roots, and native task and
byte chronology. Protocol alignment is constructed from these observations. -/
structure Native (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) where
  auxiliary : SessionInterleaving.AuxiliaryLinearization io transport.view transport.clientEndpoint transport.serverEndpoint
  timeline : SessionChronology.Boundary io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization auxiliary
  initial : SupervisorState
  started : ResourceState
  empty : initial.framer = Framer.empty
  serverSentEmpty : transport.view.sent transport.serverEndpoint started = []
  serverReceivedEmpty : transport.view.received transport.serverEndpoint started = []
  server : ServerSource io client transport initial
  entry : SessionNativeEntry.Boundary (io .server) .server
  serverScope : SessionServerStack.SourceScope io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization entry initial started
  serverPosition : serverScope.position = timeline.position
  clientSource : ClientSource io client transport
  descriptor : Fd
  allocated : ResourceState
  initialized : ResourceState
  created : (io .client).execute (Client.ofDescriptor descriptor) allocated client initialized
  clientSentEmpty : transport.view.sent transport.clientEndpoint initialized = []
  clientReceivedEmpty : transport.view.received transport.clientEndpoint initialized = []
  fresh : (timeline.journals 0).Fifo
  ambient : ∀ before after, clientSource.interference before after →
    timeline.position before ≤ timeline.position after ∧
      transport.clientSent client.descriptor after = transport.clientSent client.descriptor before ∧
      transport.clientReceived client.descriptor after = transport.clientReceived client.descriptor before
  tasks : SessionTaskOrder.NativeTasks ProtocolState ResourceState io transport.view transport.process
    transport.clientEndpoint transport.serverEndpoint transport.linearization timeline.position
  serverTask : Nat
  taskScope : SessionTaskOrder.SourceScope io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization timeline.position tasks client serverTask

def Covered (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : Native io client transport)
    (before : ResourceState) : Prop :=
  client.ProtocolCell (fun mutex => native.clientSource.scope.covers mutex native.initialized before)

theorem body_has_exchange (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : Native io client transport)
    (request : Request) (result : Result) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client request result started finished)
    (notPing : request ≠ .ping) (covered : Covered io client transport native body.before.1) :
    Nonempty (SessionInitializedSource.ContextualExchange io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
      transport.linearization native.initial native.started native.entry native.serverScope native.timeline.position client
      transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived body.before body.after) := by
  apply SessionInitializedSource.initialized_body_has_exchange io transport.view transport.process
    transport.clientEndpoint transport.serverEndpoint transport.linearization native.auxiliary native.timeline
    native.initial (native.server.basis io client transport native.initial) native.started native.empty
    native.serverSentEmpty native.serverReceivedEmpty native.entry native.serverScope client
    (native.clientSource.basis io client transport) native.descriptor native.allocated native.initialized native.created
    native.clientSentEmpty native.clientReceivedEmpty native.fresh native.ambient body.before body.after covered
    ?_ request notPing body.returned result body.success body.executed native.tasks native.serverTask native.taskScope
  exact body.locking.2.2.1

end Process.SessionTransportSource
