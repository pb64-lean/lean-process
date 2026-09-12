module

public import Process.SessionRequestSource
public import Process.GateAdmissionSource
public import Process.SessionResponsePayload
import all Process.SessionInitializedSource
import all Process.GateLeaseSource
import all Process.GateTransportSource

public section

namespace Process.SessionRegistrationSource

open Process.Effect Process.Settlement Process.Ownership Process.RegistryRetention Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

structure Registration (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished) where
  observed : SessionRequestSource.Observation io client transport native body.before body.after
  admission : GateLeaseSource.Admission (io .server) observed.source.dispatch.current.registrations group token
    observed.source.dispatch.dispatchAt observed.source.writer.readyAt
  trace : observed.source.writer.custodyTrace =
    [⟨_, .register observed.source.dispatch.current.registrations group, admission.returned⟩]
  command : observed.source.dispatch.command = .register group
  response : observed.source.writer.response = .registered token
  leader : Fd
  lease : Nat
  identity : transport.names.groupOfLease lease = identity
  lookup : admission.next.findToken? token = some ⟨token, group, leader, .tentative⟩
  live : LiveLease observed.source.writer.readyAt.kernel leader lease
  owned : InventoryOwnership admission.next observed.source.writer.readyAt.kernel

/-- The original REGISTER fixes its physical lease before the response writer
returns; no completed receive or later request is required. -/
theorem observed_registration_has_lease_at_dispatch (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (observed : SessionRequestSource.Observation io client transport native body.before body.after)
    (guardPid : Pid) (empty : native.initial.registrations = RegistrationInventory.empty guardPid native.initial.daemonPid)
    (original : RootCacheInvariant group.value identity observed.source.dispatch.dispatchAt none) :
    ∃ registration : Registration io client transport native group token identity started finished body,
      registration.observed = observed := by
  obtain ⟨admission, leader, lease, trace, physical, lookup, live, owned⟩ :=
    GateTransportSource.register_body_acquires_spawned_lease_at_dispatch io client transport group token started finished body
      native.initial.daemonPid observed.source guardPid
      ⟨⟨native.initial.heartbeat, native.initial.registrations⟩, native.initial.framer⟩ native.started empty observed.earlier
      (fun _ _ source => by simpa only [observed.quiet] using source) identity original
  obtain ⟨command, accepted⟩ := GateTransportSource.exchange_matches_body io client transport (.register group) (.registered token)
    started finished body native.initial.daemonPid observed.source
  have response := GateLeaseSource.register_reply_exact group token observed.source.writer.response accepted
  exact ⟨⟨observed, admission, trace, command, response, leader, lease, physical, lookup, live, owned⟩, rfl⟩

theorem observed_registration_has_lease (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (observed : SessionRequestSource.Observation io client transport native body.before body.after)
    (guardPid : Pid) (empty : native.initial.registrations = RegistrationInventory.empty guardPid native.initial.daemonPid)
    (original : RootCacheInvariant group.value identity started none)
    (reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (ordered : reaping.ordered started observed.source.dispatch.dispatchAt)
    (excluded : RootReapingSource.ExcludesReaping reaping identity started observed.source.dispatch.dispatchAt) :
    ∃ registration : Registration io client transport native group token identity started finished body,
      registration.observed = observed := by
  have current := RootReapingSource.interval_retains_original_identity ResourceState.kernel reaping group.value identity
    started observed.source.dispatch.dispatchAt ordered excluded original.1 original.2
  exact observed_registration_has_lease_at_dispatch io client transport native group token identity started finished body
    observed guardPid empty current

theorem Registration.payload_registered (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (registration : Registration io client transport native group token identity started finished body) :
    Guard.Client.parseResponseBytes registration.observed.source.writer.payload = .ok (.registered token) := by
  have parsed := SessionResponsePayload.Writer.payload_parses (io .server) registration.observed.source.descriptor
    registration.observed.source.dispatch.current.registrations registration.observed.source.dispatch.command
    registration.observed.source.dispatch.dispatchAt registration.observed.source.writer
  simpa only [registration.response, Response.reply] using parsed

end Process.SessionRegistrationSource
