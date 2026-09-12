module

public import Process.GateCustodySource
public import Process.GateRegistrationSource
public import Process.SessionRequestsSource
import all Process.Managed
import all Process.SessionInitializedSource
import all Process.SessionRequestsSource
import all ProcessGuard.Posix

public section

namespace Process.GateSessionSource

open Process.Effect Process.Managed Process.Settlement Process.RegistryRetention Process.RootAdmissionSource
open Process.RootPrepublicationSource Process.SessionDuplex ProcessGuard ProcessGuard.Posix

theorem signal_process_is_neutral (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (identity : Nat) (pid : Pid)
    (raw : partialIO.Frames (Neutral identity)
      (ProcessGuard.Posix.Native.killRaw (Int32.ofNat pid.toNat) ProcessGuard.Posix.Constants.signalKill)) :
    partialIO.Frames (Neutral identity) (ProcessGuard.Posix.signalProcess pid .kill) := by
  unfold ProcessGuard.Posix.signalProcess
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (Neutral.refl identity) _
  · split
    · exact PrefixSemantics.Frames.pure partialIO _ (Neutral.refl identity) _
    · exact raw

/-- The actual protected write keeps the exact registration cell registered.
The original physical lease is confirmed in the real server source. Its
continued liveness at the write is conditional only on the explicit native
retirement interval, including autonomous supervisor exit or retirement. -/
theorem borrowed_write_has_original_confirmed_custody (names : ResourceNames)
    (io : Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (cache : Memory.Boundary ConfirmationSource.Cache ResourceState (io .client))
    (origins : ∀ tentative, ConfirmationSource.Control (io .client) partialIO custody prefixCustody cache tentative)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState (io .client))
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState (io .client) roots partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      roots.atomic prefixRoots.atomic exceptions)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt)
    (rawSignal : partialIO.Frames (Neutral (names.child child))
      (ProcessGuard.Posix.Native.killRaw (Int32.ofNat child.pid.toNat) ProcessGuard.Posix.Constants.signalKill))
    (reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (calls : ActiveCalls (io .client) partialIO)
    (callers : CallerScope names (io .client) partialIO calls child owner)
    (rootSource : RootPrepublicationSource.NativeSince names (io .client) partialIO roots prefixRoots exceptions child reaping callers.source)
    (transport : CustodyTransport.Transport io source.gate.registrar.client)
    (native : SessionTransportSource.Native io source.gate.registrar.client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io source.gate.registrar.client transport native.timeline.position life)
    (anchor : ResourceState)
    (initialized : owner.RootControl (fun mutex _ => roots.contents mutex anchor none))
    (original : RootCacheInvariant child.pid (names.child child) anchor none)
    (guardPid : Pid) (empty : native.initial.registrations = RegistrationInventory.empty guardPid native.initial.daemonPid)
    (registerCovered : ∀ started finished
      (body : GateTransportSource.Body (io .client) transport.memory source.gate.registrar.client
        (.register source.gate.group) (.registered source.gate.registration.token) started finished),
      SessionTransportSource.Covered io source.gate.registrar.client transport native body.before.1)
    (prepareOrigin : ∀ started finished
      (body : GateTransportSource.Body (io .client) transport.memory source.gate.registrar.client
        (.register source.gate.group) (.registered source.gate.registration.token) started finished)
      (observed : SessionRequestSource.Observation io source.gate.registrar.client transport native body.before body.after),
      ∃ preparation : Preparation (io .client) partialIO calls owner child anchor observed.source.dispatch.dispatchAt,
        preparation.group = source.gate.group)
    (covered : SessionRequestsSource.Covered io source.gate.registrar.client transport native source.gate.registration.token)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel) :
    source.gate.group.value = child.pid ∧ source.gate.registration.processGroup = source.gate.group ∧
      source.borrowedAt = source.deliveryAt ∧ source.deliveryAt.2.phase = .registered ∧
      source.gate.registration.CustodyCell (fun mutex =>
        custody.enter mutex source.gate.atCall source.borrowedAt.1 ∧
        custody.contents mutex source.borrowedAt.1 source.borrowedAt.2 ∧
        holding mutex source.borrowedAt.1 writtenAt ∧ custody.contents mutex writtenAt source.borrowedAt.2) ∧
      ∃ (inventory next : RegistrationInventory native.initial.daemonPid) (entry : BoundProcessGroup)
        (lease : Nat) (confirmedAt : ResourceState),
        transport.names.groupOfLease lease = names.child child ∧
        AdmissionEffects.confirmProgram inventory source.gate.registration.token = .confirmed next ∧
        next.findToken? source.gate.registration.token = some { entry with phase := .confirmed } ∧
        LiveLease confirmedAt.kernel entry.leaderHandle lease ∧
        (retirements.ordered confirmedAt writtenAt →
          LeaseLifetimeSource.ExcludesRetirement retirements lease confirmedAt writtenAt →
          LiveLease writtenAt.kernel entry.leaderHandle lease) := by
  obtain ⟨childPid, groupExact, _, registerAt, registerUntil, confirmAt, confirmUntil, ⟨registerBody⟩, ⟨confirmBody⟩⟩ :=
    GateCustodySource.borrowed_write_has_request_bodies (io .client) partialIO transport.catching transport.throwing
      custody holding prefixCustody cache origins transport.memory child owner name writtenAt source
  obtain ⟨observed⟩ := SessionTransportSource.body_has_exchange io source.gate.registrar.client transport native
    (.register source.gate.group) (.registered source.gate.registration.token) registerAt registerUntil registerBody
    (by intro impossible; cases impossible) (registerCovered registerAt registerUntil registerBody)
  obtain ⟨preparation, sameGroup⟩ := prepareOrigin registerAt registerUntil registerBody observed
  obtain ⟨registered, _⟩ := GateRegistrationSource.active_prepare_acquires_original_lease names io partialIO roots prefixRoots
    exceptions catching child owner (signal_process_is_neutral (io .client) partialIO (names.child child) child.pid rawSignal)
    reaping calls callers rootSource source.gate.registrar.client transport native
    source.gate.group source.gate.registration.token registerAt registerUntil registerBody observed anchor preparation sameGroup
    initialized original guardPid empty
  obtain ⟨admission, ⟨anchored⟩⟩ := SessionRequestsSource.anchored_body io source.gate.registrar.client transport native
    life recording source.gate.group source.gate.registration.token (names.child child) registerAt registerUntil registerBody
    registered covered .confirm confirmAt confirmUntil confirmBody
  obtain ⟨next, entry, confirmed, lookup, _, live⟩ := GateTransportSource.confirm_body_retains_admitted_lease io
    source.gate.registrar.client transport source.gate.registration.token confirmAt confirmUntil confirmBody
    native.initial.daemonPid anchored.source admission.state admission.atState anchored.prior anchored.ambient admission.owned
    admission.original registered.lease admission.registered admission.live
  have borrowed := source.confirmed (io .client) custody holding child owner name writtenAt
  refine ⟨childPid, groupExact, borrowed.1, borrowed.2.1, borrowed.2.2.1,
    anchored.source.dispatch.current.registrations, next, entry, registered.lease, anchored.source.writer.readyAt,
    registered.identity, confirmed, lookup, live, ?_⟩
  intro ordered excluded
  exact LeaseLifetimeSource.interval_retains_original_lease ResourceState.kernel retirements entry.leaderHandle registered.lease
    anchored.source.writer.readyAt writtenAt ordered excluded live

end Process.GateSessionSource
