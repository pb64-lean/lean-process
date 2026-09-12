module

public import Process.CompletionOwnershipSource
public import Process.SessionRequestsSource
import all Process.CompletionOwnershipSource

public section

namespace Process.CompletionSessionSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource Process.CompletionOwnershipSource
open Process.PublicationCallerSource ProcessGuard ProcessGuard.Posix

/-- Native cells and source histories for a managed handle's release cache. -/
structure Publication (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (tasks : TaskEffects.Boundary base (io .client))
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState (io .client))
    (handle : Handle) (context : Context base (io .client) tasks references handle) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary Guard.Registration.Registration.ReleaseCache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  roots : RootSource names (io .client) partialIO context.owner context.child
  operations : OperationSource (io .client) partialIO handle
  scope : ReleaseCacheSource.PublicationScope ResourceState context.registration
  callers : NativeCallers (io .client) partialIO custody prefixCustody context.owner handle operations context.registration scope
  stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache context.registration scope
    (ResourceAdvance [])
  covered : ∀ allocationBefore initialized current stored,
    context.registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Guard.Registration.Registration.ReleaseCache))) allocationBefore mutex initialized) →
    context.registration.ReleaseCell (fun mutex => cache.contents mutex current stored) → scope.covers initialized current

structure Session (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (tasks : TaskEffects.Boundary base (io .client))
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState (io .client))
    (handle : Handle) (context : Context base (io .client) tasks references handle) where
  publication : Publication names base io partialIO tasks references handle context
  client : Guard.Client.Client
  actualClient : context.registration.ClientProperty (· = client)
  transport : CustodyTransport.Transport io client
  native : SessionTransportSource.Native io client transport
  life : SessionPhysicalChronology.NativeLife native.timeline.position
  recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life
  group : ProcessGroupId
  registeredAt : ResourceState
  registerFinished : ResourceState
  registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group)
    (.registered context.registration.token) registeredAt registerFinished
  original : SessionRegistrationSource.Registration io client transport native group context.registration.token
    (names.child context.child) registeredAt registerFinished registerBody
  covered : SessionRequestsSource.Covered io client transport native context.registration.token

theorem Session.registration_source (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (tasks : TaskEffects.Boundary base (io .client))
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState (io .client))
    (handle : Handle) (context : Context base (io .client) tasks references handle)
    (session : Session names base io partialIO tasks references handle context) :
    ∃ registration : RegistrationSource names base io partialIO tasks references handle context,
      registration.lease = session.original.lease := by
  obtain ⟨requests⟩ := SessionRequestsSource.release_requests io session.client session.transport session.native session.life
    session.recording session.group context.registration.token (names.child context.child) session.registeredAt session.registerFinished
    session.registerBody session.original session.covered context.registration session.actualClient rfl
  exact ⟨{
    custody := session.publication.custody,
    prefixCustody := session.publication.prefixCustody,
    catching := session.publication.catching,
    custodyFrames := session.publication.custodyFrames,
    cache := session.publication.cache,
    cacheFrames := session.publication.cacheFrames,
    roots := session.publication.roots,
    operations := session.publication.operations,
    scope := session.publication.scope,
    callers := session.publication.callers,
    stores := session.publication.stores,
    lease := session.original.lease,
    requests,
    covered := session.publication.covered }, rfl⟩

theorem context_completion_retires_from_session (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (native : LocalNative names base (io .client) partialIO) (polling : PollingFrameBoundary base)
    (handle : Handle) (context : Context base (io .client) native.administrative.tasks native.references handle)
    (session : Session names base io partialIO native.administrative.tasks native.references handle context) :
    ∃ resources, resources.pid = context.child.pid ∧ resources.identity = names.child context.child ∧
      resources.stdin = names.stdin context.child ∧ CompletionRetires (io .client) handle resources session.original.lease := by
  obtain ⟨registration, lease⟩ := session.registration_source names base io partialIO native.administrative.tasks native.references handle context
  obtain ⟨resources, pid, identity, stdin, completed⟩ := context_completion_retires names base io partialIO native polling handle context registration
  exact ⟨resources, pid, identity, stdin, lease ▸ completed⟩

/-- Actual launch and initialized session histories establish the physical
completion contract for public await, polling, and termination. -/
theorem launch_completion_retires_from_sessions (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (basis : LocalBasis names base (io .client) partialIO)
    (callbacks : ∀ owner child stream worker before after,
      WorkerOriginAt base (io .client) basis.administrative.tasks basis.references owner child stream worker before after →
        Nonempty (WorkerCallbacks names base (io .client) partialIO basis owner child stream worker before after))
    (polling : PollingFrameBoundary base) (throwing : ChannelEpoch.ThrowBoundary (io .client))
    (allocation : ∀ cell, Memory.AllocationBoundary cell ResourceState (io .client) (basis.memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell ResourceState (io .client) (basis.references cell))
    (launcher : Launcher) (spec : Spec) (launchBefore launchAfter : ResourceState) (handle : Handle)
    (sessions : ∀ context : Context base (io .client) basis.administrative.tasks basis.references handle,
      Nonempty (Session names base io partialIO basis.administrative.tasks basis.references handle context))
    (execution : (io .client).execute (launcher.launch spec) launchBefore (.ok handle) launchAfter) :
    ∃ resources lease, CompletionRetires (io .client) handle resources lease := by
  apply launch_completion_retires_from_callbacks names base io partialIO basis callbacks polling throwing allocation refAllocation
    launcher spec launchBefore launchAfter handle ?_ execution
  intro context
  obtain ⟨session⟩ := sessions context
  obtain ⟨registration, _⟩ := session.registration_source names base io partialIO basis.administrative.tasks basis.references handle context
  exact ⟨registration⟩

end Process.CompletionSessionSource
