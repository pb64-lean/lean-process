module

public import Process.PublicationCallerSource
public import Process.CommittedReleaseSource
public import Process.CustodyTransport
import all Process.Guard.Registration
import all Process.Guard.Client
import all Process.CommittedReleaseSource
import all Process.ReleaseCacheSource
import all Process.CompletionSource

public section

namespace Process.CachedReleaseSource

open Process.Effect Process.Managed Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix Process.Guard.Registration Process.CommittedReleaseSource
open Process.CustodyTransport


/-- A source admission and the physical lease established for its token. -/
structure Admission (names : KernelNames) (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid) where
  state : ControlEffects.Receive.State daemonPid
  atState : ResourceState
  original : BoundProcessGroup
  registered : state.control.registrations.findToken? token = some original
  owned : InventoryOwnership state.control.registrations atState.kernel
  live : LiveLease atState.kernel original.leaderHandle lease
  identity : names.groupOfLease lease = identity

/-- The original server source path for one successful public RELEASE body. -/
structure Exchange (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : ReleaseBody (io .client) transport.memory client token started finished) where
  source : AlignedExchange io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived
    client body.before body.after daemonPid
  ambient : ∀ first last, source.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last
  prior : ChannelEpoch.InputHistory (io .server) source.descriptor (SupervisorSource.Ambient (io .server))
    admission.state admission.atState source.initial source.started
  requestBeforeDispatch : KernelAdvance [] started.kernel source.dispatch.dispatchAt.kernel
  responseBeforeReturn : KernelAdvance [] source.writer.readyAt.kernel body.after.1.kernel

theorem release_body_retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : ReleaseBody (io .client) transport.memory client token started finished)
    (exchange : Exchange io client transport token identity lease daemonPid admission started finished body)
    (reaped : started.kernel.rootReaped identity = true) :
    RegistrationEpoch.Retired identity lease finished := by
  have atDispatch := exchange.requestBeforeDispatch.reaped identity reaped
  have atDispatch := (congrArg exchange.source.dispatch.dispatchAt.kernel.rootReaped admission.identity).trans atDispatch
  obtain ⟨entry, remaining, registered, confirmed, same, removed, root, absent, retired⟩ :=
    exchange.source.retires_original_lease io transport.clientRuntime transport.serverRuntime transport.memory
      transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived transport.writes transport.serverWrites
      client token transport.clientReads transport.clientWrites transport.replyReads body.before body.after body.returned body.success
      body.executed transport.view transport.process transport.clientEndpoint transport.serverEndpoint transport.linearization
      transport.reads (transport.native exchange.source.descriptor) transport.base transport.lifted transport.errors transport.names
      ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control transport.directories
      transport.stderr transport.ambient exchange.ambient admission.state admission.atState exchange.prior admission.owned
      admission.original lease admission.registered admission.live atDispatch exchange.responseBeforeReturn
  have bodyRetired : RegistrationEpoch.Retired identity lease body.after.1 := by
    exact ⟨(congrArg body.after.1.kernel.rootReaped admission.identity).symm.trans root,
      (congrArg body.after.1.kernel.groupAlive admission.identity).symm.trans absent, retired⟩
  exact bodyRetired.advance identity lease body.after.1 finished
    (transport.memoryFrames.leave _ _ _ body.locking.2.1)

/-- Source exchanges from the initialized client and supervisor histories. -/
structure Requests (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (registration : Registration) (identity lease : Nat) where
  client : Guard.Client.Client
  actualClient : registration.ClientProperty (· = client)
  transport : Transport io client
  daemonPid : Pid
  exchanges : ∀ started finished
    (body : ReleaseBody (io .client) transport.memory client registration.token started finished),
    ∃ admission : Admission transport.names registration.token identity lease daemonPid,
      Nonempty (Exchange io client transport registration.token identity lease daemonPid admission started finished body)

theorem publication_retires_original_lease
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (handle : Handle) (registration : Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : PublicationCallerSource.OperationSource (io .client) partialIO handle)
    (scope : ReleaseCacheSource.PublicationScope ResourceState registration)
    (native : PublicationCallerSource.NativeCallers (io .client) partialIO custody prefixCustody
      owner handle operations registration scope)
    (lease : Nat) (requests : Requests io registration (names.child child) lease)
    (call : ReleaseCacheSource.PublicationCall (io .client) partialIO custody prefixCustody registration)
    (source : scope.caller call.action call.before) :
    RegistrationEpoch.Retired (names.child child) lease call.invokedAt.1 := by
  obtain ⟨releasedAt, checked, reaped, released, requested⟩ :=
    PublicationCallerSource.publication_release_refines_reaping names (io .client) partialIO runtime custody prefixCustody
      catching owner child roots handle registration stdout stderr launched operations scope native call source
  have actual := requests.actualClient
  dsimp only [Registration.ClientProperty] at actual requested
  rw [actual] at requested
  obtain ⟨body⟩ := release_checked_has_body (io .client) requests.transport.catching requests.transport.throwing
    requests.transport.memory requests.client registration.token releasedAt call.invokedAt.1 checked released requested
  obtain ⟨admission, ⟨exchange⟩⟩ := requests.exchanges releasedAt call.invokedAt.1 body
  exact release_body_retires_original_lease io requests.client requests.transport registration.token (names.child child)
    lease requests.daemonPid admission releasedAt call.invokedAt.1 body exchange reaped

theorem initialized_cache_refines_retirement
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (handle : Handle) (registration : Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : PublicationCallerSource.OperationSource (io .client) partialIO handle)
    (scope : ReleaseCacheSource.PublicationScope ResourceState registration)
    (callers : PublicationCallerSource.NativeCallers (io .client) partialIO custody prefixCustody
      owner handle operations registration scope)
    (stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope
      (ResourceAdvance []))
    (lease : Nat) (requests : Requests io registration (names.child child) lease)
    (allocationBefore initialized current : ResourceState) (stored : Registration.ReleaseCache)
    (allocated : registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized))
    (covered : scope.covers initialized current)
    (contents : registration.ReleaseCell (fun mutex => cache.contents mutex current stored)) :
    RegistrationEpoch.CacheValid registration.token (names.child child) lease current stored := by
  rcases stores.latest allocationBefore initialized current stored allocated covered contents with empty |
    ⟨call, previous, source, published, entered, written, later⟩
  · rw [empty]
    exact RegistrationEpoch.CacheValid.empty registration.token (names.child child) lease current
  · have retired := publication_retires_original_lease names io partialIO runtime custody prefixCustody catching
      owner child roots handle registration stdout stderr launched operations scope callers lease requests call source
    rw [published]
    exact RegistrationEpoch.CacheValid.publish registration.token (names.child child) lease current call.receipt
      (retired.advance (names.child child) lease call.invokedAt.1 current later)

theorem source_registration_invariant
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (custodyFrames : CellFrames (io .client) custody)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client))
    (cacheFrames : CellFrames (io .client) cache)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (handle : Handle) (registration : Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : PublicationCallerSource.OperationSource (io .client) partialIO handle)
    (scope : ReleaseCacheSource.PublicationScope ResourceState registration)
    (callers : PublicationCallerSource.NativeCallers (io .client) partialIO custody prefixCustody
      owner handle operations registration scope)
    (stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope
      (ResourceAdvance []))
    (lease : Nat) (requests : Requests io registration (names.child child) lease)
    (allocationBefore initialized : ResourceState)
    (allocated : registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized))
    (covered : registration.ReleaseCell (fun mutex => ∀ current stored,
      cache.contents mutex current stored → scope.covers initialized current)) :
    CompletionSource.RegistrationInvariant (io .client) registration (names.child child) lease := by
  refine ⟨custody, cache, custodyFrames, cacheFrames, ?_⟩
  intro current stored contents
  exact initialized_cache_refines_retirement names io partialIO runtime custody prefixCustody catching cache owner child
    roots handle registration stdout stderr launched operations scope callers stores lease requests allocationBefore
    initialized current stored allocated (covered current stored contents) contents

end Process.CachedReleaseSource
