module

public import Process.CachedReleaseSource
import all Process.CachedReleaseSource
import all Process.PublicationCallerSource
import all Process.ReleaseCacheSource
import all Process.Managed
import all Process.Guard.Registration

public section

namespace Process.RetainedReleaseSource

open Process.Effect Process.Managed Process.Settlement Process.Guard.Registration
open Process.ReleaseCacheSource Process.CachedReleaseSource

/-- Private cache callers before a successful managed handle is published. -/
structure NativeCallers (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (owner : LaunchCleanupOwner) (registration : Registration) (scope : PublicationScope ResourceState registration) : Prop where
  origin : ∀ (call : PublicationCall io partialIO custody prefixCustody registration),
    scope.caller call.action call.before →
    owner.RootCallbacksControl (fun probe ready => call.action = .terminate probe ready)

theorem publication_retires_original_lease
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (registration : Registration) (scope : PublicationScope ResourceState registration)
    (native : NativeCallers (io .client) partialIO custody prefixCustody owner registration scope)
    (lease : Nat) (requests : Requests io registration (names.child child) lease)
    (call : PublicationCall (io .client) partialIO custody prefixCustody registration)
    (source : scope.caller call.action call.before) :
    RegistrationEpoch.Retired (names.child child) lease call.invokedAt.1 := by
  obtain ⟨permittedAt, releasedAt, checked, permitted, released, requested⟩ :=
    call.release_invocation (io .client) partialIO runtime custody prefixCustody catching registration
  have actual := native.origin call source
  have permission := roots.permission names (io .client) partialIO owner child
  dsimp only [LaunchCleanupOwner.RootCallbacksControl] at actual permission
  rw [actual] at permitted
  have reaped := permission permittedAt releasedAt permitted
  have client := requests.actualClient
  dsimp only [Registration.ClientProperty] at client requested
  rw [client] at requested
  obtain ⟨body⟩ := CommittedReleaseSource.release_checked_has_body (io .client)
    requests.transport.catching requests.transport.throwing requests.transport.memory requests.client registration.token
    releasedAt call.invokedAt.1 checked released requested
  obtain ⟨admission, ⟨exchange⟩⟩ := requests.exchanges releasedAt call.invokedAt.1 body
  exact release_body_retires_original_lease io requests.client requests.transport registration.token (names.child child)
    lease requests.daemonPid admission releasedAt call.invokedAt.1 body exchange reaped

theorem initialized_cache_refines_retirement
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (registration : Registration) (scope : PublicationScope ResourceState registration)
    (callers : NativeCallers (io .client) partialIO custody prefixCustody owner registration scope)
    (stores : NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance []))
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
      owner child roots registration scope callers lease requests call source
    rw [published]
    exact RegistrationEpoch.CacheValid.publish registration.token (names.child child) lease current call.receipt
      (retired.advance (names.child child) lease call.invokedAt.1 current later)

theorem source_registration_invariant
    (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (runtime : Machine.LoopBoundary (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (custodyFrames : CellFrames (io .client) custody)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client))
    (cacheFrames : CellFrames (io .client) cache)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (registration : Registration) (scope : PublicationScope ResourceState registration)
    (callers : NativeCallers (io .client) partialIO custody prefixCustody owner registration scope)
    (stores : NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance []))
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
    roots registration scope callers stores lease requests allocationBefore initialized current stored allocated
    (covered current stored contents) contents

end Process.RetainedReleaseSource
