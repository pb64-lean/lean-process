module

public import Process.GateTransportSource
public import Process.GatePipeSource
public import Process.LeaseLifetimeSource
import all Process.Guard.Registration

public section

namespace Process.GateCustodySource

open Process.Effect Process.Managed Process.Settlement Process.RegistryRetention
open ProcessGuard.Posix Process.Guard.Registration Process.GatePipeSource Process.GateTransportSource

theorem borrowed_write_has_confirm_body (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (cache : Memory.Boundary ConfirmationSource.Cache ResourceState io)
    (origins : ∀ tentative, ConfirmationSource.Control io partialIO custody prefixCustody cache tentative)
    (protocol : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : BorrowedWrite io custody holding child owner name writtenAt) :
    source.gate.registration.ClientProperty (· = source.gate.registrar.client) ∧
      ∃ started finished, Nonempty (Body io protocol source.gate.registrar.client
        (.confirm source.gate.registration.token) .acknowledged started finished) := by
  obtain ⟨_, _, sameClient, _⟩ := GatePrefixSource.gate_has_actual_register_request io catching throwing custody
    source.gate.registrar child owner source.gate.directory name source.gate.ready source.gate.group source.gate.registration
    source.gate.before source.gate.atCall source.gate.trace source.gate.invoked source.gate.observed
  obtain ⟨started, finished, receipt, requested⟩ := GateRequestSource.gate_has_actual_confirm_request io partialIO catching throwing
    custody prefixCustody cache origins source.gate.registrar child owner source.gate.directory name source.gate.ready source.gate.group
    source.gate.registration source.gate.before source.gate.atCall source.gate.trace source.gate.invoked source.gate.observed
  refine ⟨sameClient, started, finished, ?_⟩
  change source.gate.registration.authority.client = source.gate.registrar.client at sameClient
  change io.execute (source.gate.registration.authority.client.acknowledgeChecked
    (.confirm source.gate.registration.token) "unexpected CONFIRM response") started (.ok receipt) finished at requested
  rw [sameClient] at requested
  exact confirm_has_body io catching throwing protocol source.gate.registrar.client source.gate.registration.token started finished receipt requested

theorem borrowed_write_retains_confirmed_original_lease
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : BorrowedWrite (io .client) custody holding child owner name writtenAt)
    (transport : CustodyTransport.Transport io source.gate.registrar.client)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory source.gate.registrar.client
      (.confirm source.gate.registration.token) .acknowledged started finished)
    (daemonPid : Pid)
    (exchange : Exchange io source.gate.registrar.client transport (.confirm source.gate.registration.token)
      .acknowledged started finished body daemonPid)
    (admitted : ProcessGuard.ControlEffects.Receive.State daemonPid) (admittedAt : ResourceState)
    (prior : ChannelEpoch.InputHistory (io .server) exchange.descriptor (SupervisorSource.Ambient (io .server))
      admitted admittedAt exchange.initial exchange.started)
    (ambient : ∀ first last, exchange.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (owned : InventoryOwnership admitted.control.registrations admittedAt.kernel)
    (original : ProcessGuard.BoundProcessGroup) (lease : Nat)
    (registered : admitted.control.registrations.findToken? source.gate.registration.token = some original)
    (live : LiveLease admittedAt.kernel original.leaderHandle lease)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel)
    (ordered : retirements.ordered exchange.writer.readyAt writtenAt)
    (excluded : LeaseLifetimeSource.ExcludesRetirement retirements lease exchange.writer.readyAt writtenAt) :
    source.borrowedAt = source.deliveryAt ∧ source.deliveryAt.2.phase = .registered ∧
      source.gate.registration.CustodyCell (fun mutex =>
        custody.enter mutex source.gate.atCall source.borrowedAt.1 ∧
        custody.contents mutex source.borrowedAt.1 source.borrowedAt.2 ∧
        holding mutex source.borrowedAt.1 writtenAt ∧
        custody.contents mutex writtenAt source.borrowedAt.2) ∧
      ∃ (next : ProcessGuard.RegistrationInventory daemonPid) (entry : ProcessGuard.BoundProcessGroup),
        ProcessGuard.AdmissionEffects.confirmProgram exchange.dispatch.current.registrations source.gate.registration.token = .confirmed next ∧
        next.findToken? source.gate.registration.token = some { entry with phase := .confirmed } ∧
        RegistrySource.SameIdentity original entry ∧ LiveLease writtenAt.kernel entry.leaderHandle lease := by
  have borrowed := source.confirmed (io .client) custody holding child owner name writtenAt
  obtain ⟨next, entry, confirmed, lookup, same, live⟩ := confirm_body_retains_admitted_lease io source.gate.registrar.client transport
    source.gate.registration.token started finished body daemonPid exchange admitted admittedAt prior ambient owned original lease registered live
  have current := LeaseLifetimeSource.interval_retains_original_lease ResourceState.kernel retirements entry.leaderHandle lease
    exchange.writer.readyAt writtenAt ordered excluded live
  exact ⟨borrowed.1, borrowed.2.1, borrowed.2.2.1, next, entry, confirmed, lookup, same, current⟩

theorem borrowed_write_has_request_bodies (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (cache : Memory.Boundary ConfirmationSource.Cache ResourceState io)
    (origins : ∀ tentative, ConfirmationSource.Control io partialIO custody prefixCustody cache tentative)
    (protocol : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : BorrowedWrite io custody holding child owner name writtenAt) :
    source.gate.group.value = child.pid ∧ source.gate.registration.processGroup = source.gate.group ∧
      source.gate.registration.ClientProperty (· = source.gate.registrar.client) ∧
      ∃ registeredAt registeredUntil confirmedAt confirmedUntil,
        Nonempty (Body io protocol source.gate.registrar.client (.register source.gate.group)
          (.registered source.gate.registration.token) registeredAt registeredUntil) ∧
        Nonempty (Body io protocol source.gate.registrar.client (.confirm source.gate.registration.token)
          .acknowledged confirmedAt confirmedUntil) := by
  obtain ⟨childPid, groupExact, clientExact, registeredAt, registeredUntil, registered, tokenExact, requested⟩ :=
    GatePrefixSource.gate_has_actual_register_request io catching throwing custody source.gate.registrar child owner
      source.gate.directory name source.gate.ready source.gate.group source.gate.registration source.gate.before
      source.gate.atCall source.gate.trace source.gate.invoked source.gate.observed
  have registration := register_has_body io catching throwing protocol source.gate.registrar.client source.gate.group
    registeredAt registeredUntil registered requested
  obtain ⟨_, confirmedAt, confirmedUntil, confirmation⟩ := borrowed_write_has_confirm_body io partialIO catching throwing
    custody holding prefixCustody cache origins protocol child owner name writtenAt source
  exact ⟨childPid, groupExact, clientExact, registeredAt, registeredUntil, confirmedAt, confirmedUntil,
    by simpa only [tokenExact] using registration, confirmation⟩

end Process.GateCustodySource
