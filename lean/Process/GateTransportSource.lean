module

public import Process.GateLeaseSource
public import Process.RootReapingSource
public import Process.CustodyTransport
import all Process.RegistryRetention
import all Process.Settlement
import all Process.CommittedReleaseSource

public section

namespace Process.GateTransportSource

open Process.Effect Process.Managed Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix Process.CustodyTransport Process.CommittedReleaseSource

structure Body (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (client : Guard.Client.Client) (request : Request) (result : Guard.Client.Client.Result)
    (started finished : ResourceState) where
  before : ResourceState × Guard.Client.ProtocolState
  after : ResourceState × Guard.Client.ProtocolState
  returned : Guard.Client.Client.CheckedRequest client request
  success : returned.val = .ok result
  locking : client.ProtocolCell (fun mutex => memory.enter mutex started before.1 ∧
    memory.leave mutex after.1 finished ∧ memory.contents mutex before.1 before.2 ∧ memory.contents mutex after.1 after.2)
  executed : client.ExecutesRequestBody request memory.atomic before returned after

theorem register_has_body (io : MonadSemantics IO ResourceState)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (client : Guard.Client.Client) (group : ProcessGroupId) (started finished : ResourceState)
    (registered : Σ token, Guard.Client.Client.Registered group token)
    (execution : io.execute (client.registerChecked group) started (.ok registered) finished) :
    Nonempty (Body io memory client (.register group) (.registered registered.1) started finished) := by
  obtain ⟨checked, success, requested⟩ := ChannelEpoch.register_checked_request io client group started finished registered execution
  obtain ⟨before, after, initial, final, locking, body⟩ := ChannelEpoch.requestChecked_has_locked_execution
    io catching throwing memory client (.register group) started finished checked requested
  exact ⟨⟨(before, initial), (after, final), checked, success, locking, body⟩⟩

theorem confirm_has_body (io : MonadSemantics IO ResourceState)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (client : Guard.Client.Client) (token : RegistrationToken) (started finished : ResourceState)
    (receipt : Guard.Client.Client.Acknowledged (.confirm token))
    (execution : io.execute (client.acknowledgeChecked (.confirm token) "unexpected CONFIRM response")
      started (.ok receipt) finished) :
    Nonempty (Body io memory client (.confirm token) .acknowledged started finished) := by
  obtain ⟨checked, success, requested⟩ := ChannelEpoch.acknowledge_checked_request io client (.confirm token)
    "unexpected CONFIRM response" started finished receipt execution
  obtain ⟨before, after, initial, final, locking, body⟩ := ChannelEpoch.requestChecked_has_locked_execution
    io catching throwing memory client (.confirm token) started finished checked requested
  exact ⟨⟨(before, initial), (after, final), checked, success, locking, body⟩⟩

abbrev Exchange (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (request : Request) (result : Guard.Client.Client.Result) (started finished : ResourceState)
    (body : Body (io .client) transport.memory client request result started finished) (daemonPid : Pid) :=
  AlignedExchange io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived
    client body.before body.after daemonPid

theorem exchange_matches_body (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (request : Request) (result : Guard.Client.Client.Result) (started finished : ResourceState)
    (body : Body (io .client) transport.memory client request result started finished) (daemonPid : Pid)
    (exchange : Exchange io client transport request result started finished body daemonPid) :
    exchange.dispatch.command = request ∧ Guard.Client.Client.checkReply request exchange.writer.response.reply = .ok result := by
  have matched := exchange.matches_request io transport.clientRuntime transport.serverRuntime transport.memory
    transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived transport.writes transport.serverWrites
    client request result transport.clientReads transport.clientWrites transport.replyReads body.before body.after body.returned
    body.success body.executed transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization transport.reads (transport.native exchange.descriptor)
  exact ⟨matched.1, matched.2.1⟩

theorem register_body_acquires_spawned_lease_at_dispatch (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client) (group : ProcessGroupId) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.register group) (.registered token) started finished body daemonPid)
    (guardPid : Pid) (initial : ControlEffects.Receive.State daemonPid) (initializedAt : ResourceState)
    (empty : initial.control.registrations = RegistrationInventory.empty guardPid daemonPid)
    (prior : ChannelEpoch.InputHistory (io .server) exchange.descriptor (SupervisorSource.Ambient (io .server))
      initial initializedAt exchange.initial exchange.started)
    (source : ∀ first last, exchange.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (identity : Nat) (original : RootCacheInvariant group.value identity exchange.dispatch.dispatchAt none) :
    ∃ (admission : GateLeaseSource.Admission (io .server) exchange.dispatch.current.registrations group token
        exchange.dispatch.dispatchAt exchange.writer.readyAt) (leader : Fd) (lease : Nat),
      exchange.writer.custodyTrace = [⟨_, .register exchange.dispatch.current.registrations group, admission.returned⟩] ∧
      transport.names.groupOfLease lease = identity ∧
      admission.next.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease exchange.writer.readyAt.kernel leader lease ∧ InventoryOwnership admission.next exchange.writer.readyAt.kernel := by
  have initialized : InventoryOwnership initial.control.registrations initializedAt.kernel := by
    rw [empty]
    exact empty_inventory_ownership guardPid daemonPid initializedAt.kernel
  have initialOwned := ControlRetention.input_history_preserves_inventory transport.base (io .server) transport.lifted transport.serverRuntime
    transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control
    transport.directories transport.stderr transport.ambient exchange.descriptor _ _ _ _ initialized prior
  have atDispatch := ControlSourceLease.dispatch_preserves_original_leases transport.base (io .server) transport.lifted transport.serverRuntime
    transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control
    transport.directories transport.stderr transport.ambient exchange.descriptor exchange.initial exchange.started exchange.dispatch source initialOwned
  obtain ⟨requested, accepted⟩ := exchange_matches_body io client transport (.register group) (.registered token)
    started finished body daemonPid exchange
  exact GateLeaseSource.writer_register_owns_original_lease (io .server) transport.names ResourceState.kernel transport.pidfd transport.frames
    exchange.descriptor exchange.dispatch.current.registrations exchange.dispatch.command exchange.dispatch.dispatchAt exchange.writer
    group token requested accepted identity original.1 atDispatch.2.1

theorem register_body_acquires_spawned_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client) (group : ProcessGroupId) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.register group) (.registered token) started finished body daemonPid)
    (guardPid : Pid) (initial : ControlEffects.Receive.State daemonPid) (initializedAt : ResourceState)
    (empty : initial.control.registrations = RegistrationInventory.empty guardPid daemonPid)
    (prior : ChannelEpoch.InputHistory (io .server) exchange.descriptor (SupervisorSource.Ambient (io .server))
      initial initializedAt exchange.initial exchange.started)
    (source : ∀ first last, exchange.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (identity : Nat) (original : RootCacheInvariant group.value identity started none)
    (reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (ordered : reaping.ordered started exchange.dispatch.dispatchAt)
    (excluded : RootReapingSource.ExcludesReaping reaping identity started exchange.dispatch.dispatchAt) :
    ∃ (admission : GateLeaseSource.Admission (io .server) exchange.dispatch.current.registrations group token
        exchange.dispatch.dispatchAt exchange.writer.readyAt) (leader : Fd) (lease : Nat),
      exchange.writer.custodyTrace = [⟨_, .register exchange.dispatch.current.registrations group, admission.returned⟩] ∧
      transport.names.groupOfLease lease = identity ∧
      admission.next.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease exchange.writer.readyAt.kernel leader lease ∧ InventoryOwnership admission.next exchange.writer.readyAt.kernel := by
  have original := RootReapingSource.interval_retains_original_identity ResourceState.kernel reaping group.value identity
    started exchange.dispatch.dispatchAt ordered excluded original.1 original.2
  exact register_body_acquires_spawned_lease_at_dispatch io client transport group token started finished body
    daemonPid exchange guardPid initial initializedAt empty prior source identity original

theorem confirm_body_has_authority (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.confirm token) .acknowledged started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.confirm token) .acknowledged started finished body daemonPid) :
    exchange.writer.readyAt = exchange.dispatch.dispatchAt ∧
      ∃ (next : RegistrationInventory daemonPid) (entry : BoundProcessGroup),
        AdmissionEffects.confirmProgram exchange.dispatch.current.registrations token = .confirmed next ∧
        exchange.dispatch.current.registrations.findToken? token = some entry ∧
        next.findToken? token = some { entry with phase := .confirmed } := by
  obtain ⟨requested, accepted⟩ := exchange_matches_body io client transport (.confirm token) .acknowledged
    started finished body daemonPid exchange
  exact GateLeaseSource.writer_confirm_has_authority (io .server) exchange.descriptor exchange.dispatch.current.registrations
    exchange.dispatch.command exchange.dispatch.dispatchAt exchange.writer token requested accepted

theorem confirm_body_retains_admitted_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.confirm token) .acknowledged started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.confirm token) .acknowledged started finished body daemonPid)
    (admitted : ControlEffects.Receive.State daemonPid) (admittedAt : ResourceState)
    (prior : ChannelEpoch.InputHistory (io .server) exchange.descriptor (SupervisorSource.Ambient (io .server))
      admitted admittedAt exchange.initial exchange.started)
    (source : ∀ first last, exchange.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (owned : InventoryOwnership admitted.control.registrations admittedAt.kernel)
    (original : BoundProcessGroup) (lease : Nat)
    (registered : admitted.control.registrations.findToken? token = some original)
    (live : LiveLease admittedAt.kernel original.leaderHandle lease) :
    ∃ (next : RegistrationInventory daemonPid) (entry : BoundProcessGroup),
      AdmissionEffects.confirmProgram exchange.dispatch.current.registrations token = .confirmed next ∧
      next.findToken? token = some { entry with phase := .confirmed } ∧
      RegistrySource.SameIdentity original entry ∧ LiveLease exchange.writer.readyAt.kernel entry.leaderHandle lease := by
  obtain ⟨sameWorld, next, entry, confirmed, lookup, marked⟩ := confirm_body_has_authority io client transport token
    started finished body daemonPid exchange
  have epochOwned := ControlRetention.input_history_preserves_inventory transport.base (io .server) transport.lifted transport.serverRuntime
    transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control
    transport.directories transport.stderr transport.ambient exchange.descriptor admitted exchange.initial admittedAt exchange.started owned prior
  have firstRetained := ControlLease.input_history_retains transport.base (io .server) transport.lifted transport.serverRuntime transport.errors
    transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control transport.directories
    transport.stderr transport.ambient exchange.descriptor admitted exchange.initial admittedAt exchange.started owned prior
  have firstForward := RegistrySource.input_history_advances_inventory (io .server) exchange.descriptor _ _ _ _ _ prior
  obtain ⟨nextForward, _, nextRetained⟩ := ControlSourceLease.dispatch_preserves_original_leases transport.base (io .server) transport.lifted
    transport.serverRuntime transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames
    transport.control transport.directories transport.stderr transport.ambient exchange.descriptor exchange.initial exchange.started exchange.dispatch source epochOwned
  have forward := RegistrySource.Forward.trans firstForward nextForward
  have retained := RegistryLease.Retains.trans _ _ _ _ _ _ firstForward nextForward firstRetained nextRetained
  have same := forward.retains_token_identity _ _ token original entry registered lookup
  have currentLease := retained token original entry lease registered lookup live
  rw [same.2.2] at currentLease
  refine ⟨next, entry, confirmed, marked, same, ?_⟩
  rw [sameWorld]
  exact currentLease

end Process.GateTransportSource
