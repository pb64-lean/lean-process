module

public import Process.GateSessionSource

public section

namespace Process.GateSessionContext

open Process.Effect Process.Managed Process.Settlement Process.RegistryRetention Process.RootAdmissionSource
open Process.RootPrepublicationSource Process.SessionDuplex ProcessGuard ProcessGuard.Posix

/-- Primitive native models, actual private source coverage, and the explicit
original-root anchor for one protected gate write. No exchange, admission,
confirmation, or lease-retirement correctness is supplied by this context. -/
structure Context (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt) where
  partialIO : PrefixSemantics IO (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  cache : Memory.Boundary ConfirmationSource.Cache ResourceState (io .client)
  origins : ∀ tentative, ConfirmationSource.Control (io .client) partialIO custody prefixCustody cache tentative
  roots : Memory.Boundary (Option RootEffects.Observation) ResourceState (io .client)
  prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState (io .client) roots partialIO
  exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic
  catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic prefixRoots.atomic exceptions
  rawSignal : partialIO.Frames (Neutral (names.child child))
    (ProcessGuard.Posix.Native.killRaw (Int32.ofNat child.pid.toNat) ProcessGuard.Posix.Constants.signalKill)
  reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel
  calls : ActiveCalls (io .client) partialIO
  callers : CallerScope names (io .client) partialIO calls child owner
  rootSource : RootPrepublicationSource.NativeSince names (io .client) partialIO roots prefixRoots exceptions child reaping callers.source
  transport : CustodyTransport.Transport io source.gate.registrar.client
  native : SessionTransportSource.Native io source.gate.registrar.client transport
  life : SessionPhysicalChronology.NativeLife native.timeline.position
  recording : SessionPhysicalChronology.Recording io source.gate.registrar.client transport native.timeline.position life
  anchor : ResourceState
  initialized : owner.RootControl (fun mutex _ => roots.contents mutex anchor none)
  original : RootCacheInvariant child.pid (names.child child) anchor none
  guardPid : Pid
  empty : native.initial.registrations = RegistrationInventory.empty guardPid native.initial.daemonPid
  registerCovered : ∀ started finished
    (body : GateTransportSource.Body (io .client) transport.memory source.gate.registrar.client
      (.register source.gate.group) (.registered source.gate.registration.token) started finished),
    SessionTransportSource.Covered io source.gate.registrar.client transport native body.before.1
  prepareOrigin : ∀ started finished
    (body : GateTransportSource.Body (io .client) transport.memory source.gate.registrar.client
      (.register source.gate.group) (.registered source.gate.registration.token) started finished)
    (observed : SessionRequestSource.Observation io source.gate.registrar.client transport native body.before body.after),
    ∃ preparation : Preparation (io .client) partialIO calls owner child anchor observed.source.dispatch.dispatchAt,
      preparation.group = source.gate.group
  covered : SessionRequestsSource.Covered io source.gate.registrar.client transport native source.gate.registration.token

def PhysicalCustody (names : ResourceNames) (kernelNames : Ownership.KernelNames)
    (child : IO.Process.Child PipedConfig) (token : RegistrationToken) (writtenAt : ResourceState)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel) : Prop :=
  ∃ (daemonPid : Pid) (inventory next : RegistrationInventory daemonPid) (entry : BoundProcessGroup)
    (lease : Nat) (confirmedAt : ResourceState),
    kernelNames.groupOfLease lease = names.child child ∧
    AdmissionEffects.confirmProgram inventory token = .confirmed next ∧
    next.findToken? token = some { entry with phase := .confirmed } ∧
    LiveLease confirmedAt.kernel entry.leaderHandle lease ∧
    (retirements.ordered confirmedAt writtenAt →
      LeaseLifetimeSource.ExcludesRetirement retirements lease confirmedAt writtenAt →
      LiveLease writtenAt.kernel entry.leaderHandle lease)

theorem context_has_physical_custody (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt)
    (context : Context names io custody holding child owner name writtenAt source)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel) :
    source.gate.group.value = child.pid ∧ source.gate.registration.processGroup = source.gate.group ∧
      source.borrowedAt = source.deliveryAt ∧ source.deliveryAt.2.phase = .registered ∧
      source.gate.registration.CustodyCell (fun mutex =>
        custody.enter mutex source.gate.atCall source.borrowedAt.1 ∧
        custody.contents mutex source.borrowedAt.1 source.borrowedAt.2 ∧
        holding mutex source.borrowedAt.1 writtenAt ∧ custody.contents mutex writtenAt source.borrowedAt.2) ∧
      PhysicalCustody names context.transport.names child source.gate.registration.token writtenAt retirements := by
  obtain ⟨pid, group, entered, registered, held, inventory, next, entry, lease, confirmedAt, physical⟩ :=
    GateSessionSource.borrowed_write_has_original_confirmed_custody names io context.partialIO custody holding
      context.prefixCustody context.cache context.origins context.roots context.prefixRoots context.exceptions context.catching
      child owner name writtenAt source context.rawSignal context.reaping context.calls context.callers context.rootSource
      context.transport context.native context.life context.recording context.anchor context.initialized context.original
      context.guardPid context.empty context.registerCovered context.prepareOrigin context.covered retirements
  exact ⟨pid, group, entered, registered, held, context.native.initial.daemonPid, inventory, next, entry, lease, confirmedAt, physical⟩

end Process.GateSessionContext
