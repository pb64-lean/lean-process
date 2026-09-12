module

public import Process.RetainedOwnershipSource
public import Process.SessionRequestsSource
import all Process.Guard.Registration
import all Process.RetainedOwnershipSource

public section

namespace Process.RetainedSessionSource

open Process.Effect Process.Managed Process.Settlement Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix Process.Guard.Registration

structure ReleaseBasis (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (registration : Registration) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  scope : ReleaseCacheSource.PublicationScope ResourceState registration
  callers : RetainedReleaseSource.NativeCallers (io .client) partialIO custody prefixCustody owner registration scope
  stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance [])
  covered : ∀ allocationBefore initialized current stored,
    registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized) →
    registration.ReleaseCell (fun mutex => cache.contents mutex current stored) → scope.covers initialized current

structure AbortBasis (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (child : IO.Process.Child PipedConfig)
    (registration : TentativeRegistration) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary AbortCacheSource.Cache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  scope : AbortCacheSource.PublicationScope ResourceState registration
  stores : AbortCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance [])
  covered : ∀ allocationBefore initialized current stored,
    registration.AbortCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : AbortCacheSource.Cache))) allocationBefore mutex initialized) →
    registration.AbortCell (fun mutex => cache.contents mutex current (some stored)) → scope.covers initialized current

theorem release_from_initialized_session (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (registration : Registration) (basis : ReleaseBasis names io partialIO owner child registration)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (group : ProcessGroupId) (token : RegistrationToken) (registeredAt registerFinished : ResourceState)
    (registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group)
      (.registered token) registeredAt registerFinished)
    (original : SessionRegistrationSource.Registration io client transport native group token
      (names.child child) registeredAt registerFinished registerBody)
    (covered : SessionRequestsSource.Covered io client transport native token)
    (actualClient : registration.ClientProperty (· = client)) (sameToken : registration.token = token) :
    Nonempty (RetainedOwnershipSource.ReleaseSource names io partialIO owner child roots registration original.lease) := by
  obtain ⟨requests⟩ := SessionRequestsSource.release_requests io client transport native life recording group token
    (names.child child) registeredAt registerFinished registerBody original covered registration actualClient sameToken
  exact ⟨{
    custody := basis.custody, prefixCustody := basis.prefixCustody, catching := basis.catching,
    custodyFrames := basis.custodyFrames, cache := basis.cache, cacheFrames := basis.cacheFrames,
    scope := basis.scope, callers := basis.callers, stores := basis.stores, requests, covered := basis.covered }⟩

theorem abort_from_initialized_session (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (child : IO.Process.Child PipedConfig)
    (registration : TentativeRegistration) (basis : AbortBasis names io partialIO child registration)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (group : ProcessGroupId) (token : RegistrationToken) (registeredAt registerFinished : ResourceState)
    (registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group)
      (.registered token) registeredAt registerFinished)
    (original : SessionRegistrationSource.Registration io client transport native group token
      (names.child child) registeredAt registerFinished registerBody)
    (covered : SessionRequestsSource.Covered io client transport native token)
    (actualClient : registration.ClientProperty (· = client)) (sameToken : registration.token = token) :
    Nonempty (RetainedOwnershipSource.AbortSource names io partialIO child registration original.lease) := by
  obtain ⟨requests⟩ := SessionRequestsSource.abort_requests io client transport native life recording group token
    (names.child child) registeredAt registerFinished registerBody original covered registration actualClient sameToken
  exact ⟨{
    custody := basis.custody, prefixCustody := basis.prefixCustody, custodyFrames := basis.custodyFrames,
    cache := basis.cache, cacheFrames := basis.cacheFrames, scope := basis.scope, stores := basis.stores,
    requests, covered := basis.covered }⟩

structure Session (io : Side → MonadSemantics IO ResourceState) (identity lease : Nat) (token : RegistrationToken) where
  client : Guard.Client.Client
  transport : CustodyTransport.Transport io client
  native : SessionTransportSource.Native io client transport
  life : SessionPhysicalChronology.NativeLife native.timeline.position
  recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life
  group : ProcessGroupId
  registeredAt : ResourceState
  registerFinished : ResourceState
  registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group)
    (.registered token) registeredAt registerFinished
  original : SessionRegistrationSource.Registration io client transport native group token identity registeredAt registerFinished registerBody
  exactLease : original.lease = lease
  covered : SessionRequestsSource.Covered io client transport native token

structure ReleaseSession (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (registration : Registration) (lease : Nat) extends Session io (names.child child) lease registration.token where
  basis : ReleaseBasis names io partialIO owner child registration
  actualClient : registration.ClientProperty (· = client)

structure AbortSession (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (child : IO.Process.Child PipedConfig)
    (registration : TentativeRegistration) (lease : Nat) extends Session io (names.child child) lease registration.token where
  basis : AbortBasis names io partialIO child registration
  actualClient : registration.ClientProperty (· = client)

structure Sources (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : RegistrationToken → Nat) where
  roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child
  preGate : RetainedOwnershipSource.PreGateSource names (io .client) owner child
  release : ∀ registration before after, owner.ReadsGuardedCustody (io .client) registration before after →
    Nonempty (ReleaseSession names io partialIO owner child registration (leases registration.token))
  abort : ∀ registration before after, owner.ReadsTentativeCustody (io .client) registration before after →
    Nonempty (AbortSession names io partialIO child registration (leases registration.token))

def Sources.custodySource (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : RegistrationToken → Nat) (sources : Sources names io partialIO owner child leases) :
    RetainedOwnershipSource.CustodySource names io partialIO owner child leases where
  roots := sources.roots
  preGate := sources.preGate
  release := by
    intro registration before after read
    obtain ⟨session⟩ := sources.release registration before after read
    have source := release_from_initialized_session names io partialIO owner child sources.roots registration session.basis
      session.client session.transport session.native session.life session.recording session.group registration.token
      session.registeredAt session.registerFinished session.registerBody session.original session.covered session.actualClient rfl
    exact session.exactLease ▸ source
  abort := by
    intro registration before after read
    obtain ⟨session⟩ := sources.abort registration before after read
    have source := abort_from_initialized_session names io partialIO child registration session.basis session.client session.transport
      session.native session.life session.recording session.group registration.token session.registeredAt session.registerFinished
      session.registerBody session.original session.covered session.actualClient rfl
    exact session.exactLease ▸ source

theorem custody_source_from_sessions (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : RegistrationToken → Nat) (sources : Sources names io partialIO owner child leases) :
    ∃ source : RetainedOwnershipSource.CustodySource names io partialIO owner child leases,
      source.roots = sources.roots ∧ source.preGate = sources.preGate :=
  ⟨sources.custodySource names io partialIO owner child leases, rfl, rfl⟩

/-- Retained cleanup consumes initialized registration sessions and actual
cache, callback, and local-resource source histories. -/
theorem source_close_retires_from_sessions (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : RegistrationToken → Nat) (sources : Sources names io partialIO owner child leases)
    (basis : RetainedOwnershipSource.LocalBasis names base (io .client) partialIO owner child sources.roots)
    (first : RetainedOwnershipSource.FirstCallbacks base (io .client) partialIO basis.scheduler owner child basis.workersAt)
    (workers : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (RetainedOwnershipSource.ReferenceCallbacks names base (io .client) partialIO basis.administrative.tasks stream
        (basis.administrative.references stream) owner child log destination basis.workersAt)))
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState (io .client)) (frames : CellFrames (io .client) memory)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState (io .client) memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (completions : RetainedCompletionSource.WriterSource (io .client) memory partialIO prefixMemory exceptions owner)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : (io .client).execute owner.closeChecked before (.ok completion) after) :
    ∃ resources, resources.pid = child.pid ∧ resources.identity = names.child child ∧ resources.stdin = names.stdin child ∧
      RetainedOwnershipSource.Retired owner resources leases completion after :=
  RetainedOwnershipSource.source_close_retires_from_callbacks names base io partialIO owner child leases
    (sources.custodySource names io partialIO owner child leases) basis first workers memory frames prefixMemory exceptions catching
    completions before after completion execution

end Process.RetainedSessionSource
