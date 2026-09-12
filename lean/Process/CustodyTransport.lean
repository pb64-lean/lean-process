module

public import Process.CommittedReleaseSource
public import Process.Settlement

public section

namespace Process.CustodyTransport

open Process.Effect Process.Managed Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix

/-- Native protocol, mutex, and kernel contracts shared by the source exchanges. -/
structure Transport (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) where
  clientRuntime : Machine.LoopBoundary (io .client)
  serverRuntime : Machine.LoopBoundary (io .server)
  memory : Memory.Boundary Guard.Client.ProtocolState ResourceState (io .client)
  memoryFrames : CellFrames (io .client) memory
  catching : CatchBoundary IO (io .client)
  throwing : ChannelEpoch.ThrowBoundary (io .client)
  clientSent : Fd → ResourceState → List UInt8
  clientReceived : Fd → ResourceState → List UInt8
  serverSent : Fd → ResourceState → List UInt8
  serverReceived : Fd → ResourceState → List UInt8
  writes : Channel.WriteJournalBoundary (io .client) clientSent
  serverWrites : Channel.WriteJournalBoundary (io .server) serverSent
  clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor)
  clientWrites : Channel.WriteFrameBoundary (io .client) (clientReceived client.descriptor)
  replyReads : Channel.ReadJournalBoundary (io .client) clientReceived
  reads : ControlObservation.ReadJournalBoundary (io .server) serverReceived
  native : ∀ descriptor, ControlObservation.Native (io .server) (serverReceived descriptor)
  view : SessionSource.DuplexView ResourceState
  process : SessionDuplex.Side → Nat
  clientEndpoint : Nat
  serverEndpoint : Nat
  linearization : SessionDuplex.NativeLinearization ResourceState io view process clientEndpoint serverEndpoint
  base : MonadSemantics BaseIO ResourceState
  lifted : BaseLiftBoundary base (io .server)
  errors : ExceptionBoundary IO (io .server)
  names : KernelNames
  pidfd : ProjectedNativeBoundary names (io .server) ResourceState.kernel
  frames : NativeFrames (io .server) ResourceState.kernel
  sendFrames : WriteFrames (io .server) ResourceState.kernel
  control : ControlRetention.NativeBoundary (io .server) ResourceState.kernel
  directories : SupervisorRetention.DirectoryView ResourceState
  stderr : IO.FS.Stream
  ambient : SupervisorRetention.NativeBoundary base (io .server) errors ResourceState.kernel directories stderr

end Process.CustodyTransport
