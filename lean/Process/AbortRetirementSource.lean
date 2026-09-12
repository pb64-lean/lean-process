module

public import Process.AbortCacheSource
public import Process.CachedReleaseSource
public import Process.GateTransportSource
import all Process.AbortCacheSource
import all Process.CachedReleaseSource
import all Process.GateTransportSource
import all Process.Guard.Registration
import all Process.Guard.Client
import all Process.RegistrySource
import all Process.RegistryLease
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects

public section

namespace Process.AbortRetirementSource

open Process.Effect Process.Managed Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix Process.Guard.Registration Process.CustodyTransport Process.GateTransportSource

theorem abort_has_body (io : MonadSemantics IO ResourceState)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Guard.Client.ProtocolState ResourceState io)
    (client : Guard.Client.Client) (token : RegistrationToken) (started finished : ResourceState)
    (receipt : Guard.Client.Client.Acknowledged (.abort token))
    (execution : io.execute (client.acknowledgeChecked (.abort token) "unexpected ABORT response")
      started (.ok receipt) finished) :
    Nonempty (Body io memory client (.abort token) .acknowledged started finished) := by
  obtain ⟨checked, success, requested⟩ := ChannelEpoch.acknowledge_checked_request io client (.abort token)
    "unexpected ABORT response" started finished receipt execution
  obtain ⟨before, after, initial, final, locking, body⟩ := ChannelEpoch.requestChecked_has_locked_execution
    io catching throwing memory client (.abort token) started finished checked requested
  exact ⟨⟨(before, initial), (after, final), checked, success, locking, body⟩⟩

structure Exchange (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.abort token) .acknowledged started finished) where
  source : GateTransportSource.Exchange io client transport (.abort token) .acknowledged started finished body daemonPid
  ambient : ∀ first last, source.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last
  prior : ChannelEpoch.InputHistory (io .server) source.descriptor (SupervisorSource.Ambient (io .server))
    admission.state admission.atState source.initial source.started
  responseBeforeReturn : KernelAdvance [] source.writer.readyAt.kernel body.after.1.kernel

theorem abort_body_retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.abort token) .acknowledged started finished)
    (exchange : Exchange io client transport token identity lease daemonPid admission started finished body) :
    finished.kernel.leaseRetired lease = true := by
  obtain ⟨command, accepted⟩ := exchange_matches_body io client transport (.abort token) .acknowledged started finished
    body daemonPid exchange.source
  have response : exchange.source.writer.response = .ok := by
    cases response : exchange.source.writer.response <;>
      simp_all [Guard.Client.Client.checkReply, Response.reply, pure, Except.pure]
  have responding : InvokesWhere (CustodyEffects.Operation.Sends exchange.source.descriptor .ok)
      (CustodyEffects.program exchange.source.descriptor exchange.source.dispatch.current.registrations (.abort token))
      exchange.source.writer.custodyTrace := by
    simpa only [command, response] using exchange.source.writer.responding
  obtain ⟨aborted, remaining, success, exactTrace⟩ := CustodyEffects.abort_send_exact exchange.source.descriptor
    exchange.source.dispatch.current.registrations token exchange.source.writer.custodyTrace responding
  obtain ⟨trace, executed⟩ := aborted.property
  rw [success] at executed
  obtain ⟨entry, lookup, phase, removed, nativeTrace⟩ := AdmissionEffects.abort_success_retires_tentative
    exchange.source.dispatch.current.registrations remaining token trace executed
  have initialOwned := ControlRetention.input_history_preserves_inventory transport.base (io .server) transport.lifted
    transport.serverRuntime transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames
    transport.sendFrames transport.control transport.directories transport.stderr transport.ambient exchange.source.descriptor
    admission.state exchange.source.initial admission.atState exchange.source.started admission.owned exchange.prior
  have firstRetained := ControlLease.input_history_retains transport.base (io .server) transport.lifted transport.serverRuntime
    transport.errors transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames transport.control
    transport.directories transport.stderr transport.ambient exchange.source.descriptor admission.state exchange.source.initial
    admission.atState exchange.source.started admission.owned exchange.prior
  have firstForward := RegistrySource.input_history_advances_inventory (io .server) exchange.source.descriptor _ _ _ _ _ exchange.prior
  obtain ⟨nextForward, currentOwned, nextRetained⟩ := ControlSourceLease.dispatch_preserves_original_leases transport.base
    (io .server) transport.lifted transport.serverRuntime transport.errors transport.names ResourceState.kernel transport.pidfd
    transport.frames transport.sendFrames transport.control transport.directories transport.stderr transport.ambient
    exchange.source.descriptor exchange.source.initial exchange.source.started exchange.source.dispatch exchange.ambient initialOwned
  have forward := RegistrySource.Forward.trans firstForward nextForward
  have retained := RegistryLease.Retains.trans _ _ _ _ _ _ firstForward nextForward firstRetained nextRetained
  have same := forward.retains_token_identity _ _ token admission.original entry admission.registered lookup
  have currentLease := retained token admission.original entry lease admission.registered lookup admission.live
  rw [same.2.2] at currentLease
  obtain ⟨remaining, tentative, removed, retired⟩ := abort_response_io_refines_retirement transport.names (io .server)
    ResourceState.kernel transport.pidfd exchange.source.descriptor exchange.source.dispatch.current.registrations token entry
    lease exchange.source.dispatch.dispatchAt exchange.source.writer.readyAt exchange.source.writer.custodyTrace lookup currentLease.1
    responding (by simpa only [command] using exchange.source.writer.executed)
  have returned := exchange.responseBeforeReturn.retired lease retired
  exact (transport.memoryFrames.leave _ _ _ body.locking.2.1).kernel.retired lease returned

structure Requests (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (tentative : TentativeRegistration) (identity lease : Nat) where
  client : Guard.Client.Client
  actualClient : tentative.ClientProperty (· = client)
  transport : Transport io client
  daemonPid : Pid
  exchanges : ∀ started finished
    (body : Body (io .client) transport.memory client (.abort tentative.token) .acknowledged started finished),
    ∃ admission : CachedReleaseSource.Admission transport.names tentative.token identity lease daemonPid,
      Nonempty (Exchange io client transport tentative.token identity lease daemonPid admission started finished body)

theorem cached_abort_retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (cache : Memory.Boundary AbortCacheSource.Cache ResourceState (io .client))
    (tentative : TentativeRegistration) (identity lease : Nat) (requests : Requests io tentative identity lease)
    (scope : AbortCacheSource.PublicationScope ResourceState tentative)
    (native : AbortCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache tentative scope (ResourceAdvance []))
    (allocationBefore initialized current : ResourceState)
    (stored : Σ token, Guard.Client.Client.Acknowledged (.abort token))
    (allocated : tentative.AbortCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : AbortCacheSource.Cache))) allocationBefore mutex initialized))
    (covered : scope.covers initialized current)
    (contents : tentative.AbortCell (fun mutex => cache.contents mutex current (some stored))) :
    stored.1 = tentative.token ∧ current.kernel.leaseRetired lease = true := by
  obtain ⟨sameToken, call, caller, phase, requested, later⟩ := AbortCacheSource.cached_abort_has_source_request
    (io .client) partialIO custody prefixCustody cache tentative scope (ResourceAdvance []) native
    allocationBefore initialized current stored allocated covered contents
  have client := requests.actualClient
  dsimp only [TentativeRegistration.ClientProperty] at client requested
  rw [client] at requested
  obtain ⟨body⟩ := abort_has_body (io .client) requests.transport.catching requests.transport.throwing requests.transport.memory
    requests.client tentative.token call.before.1 call.invokedAt.1 call.receipt requested
  obtain ⟨admission, ⟨exchange⟩⟩ := requests.exchanges call.before.1 call.invokedAt.1 body
  have retired := abort_body_retires_original_lease io requests.client requests.transport tentative.token identity lease
    requests.daemonPid admission call.before.1 call.invokedAt.1 body exchange
  exact ⟨sameToken, later.kernel.retired lease retired⟩

private theorem retained_abort_retires (io : MonadSemantics IO ResourceState)
    (cache : Memory.Boundary AbortCacheSource.Cache ResourceState io) (frames : CellFrames io cache)
    (tentative : TentativeRegistration) (lease : Nat)
    (valid : tentative.AbortCell (fun mutex => ∀ state stored,
      cache.contents mutex state (some stored) → state.kernel.leaseRetired lease = true))
    (before after : ResourceState) (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token))
    (executed : io.execute (TentativeRegistration.retainedAbort tentative.authority) before (.ok receipt) after) :
    after.kernel.leaseRetired lease = true := by
  obtain ⟨readAt, stored, read, returned⟩ := io.bind_inv executed
  cases stored with
  | none => cases (io.pure_inv returned).1
  | some stored =>
    obtain ⟨token, evidence⟩ := stored
    dsimp only at returned
    split at returned
    · obtain ⟨_, unchanged⟩ := io.pure_inv returned
      cases unchanged
      obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, read⟩ := cache.lock_inv read
      obtain ⟨same, unchanged⟩ := cache.get_inv read
      cases unchanged
      have retired := valid first ⟨token, evidence⟩ (same ▸ initialCell)
      exact (frames.leave _ _ _ left).kernel.retired lease retired
    · cases (io.pure_inv returned).1

private theorem abort_receipt_from_cache (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io) (custodyFrames : CellFrames io custody)
    (cache : Memory.Boundary AbortCacheSource.Cache ResourceState io) (cacheFrames : CellFrames io cache)
    (tentative : TentativeRegistration) (lease : Nat)
    (valid : tentative.AbortCell (fun mutex => ∀ state stored,
      cache.contents mutex state (some stored) → state.kernel.leaseRetired lease = true))
    (before after : ResourceState) (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token))
    (executed : io.execute tentative.abortReceipt before (.ok receipt) after) :
    after.kernel.leaseRetired lease = true := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, body⟩ := custody.lock_inv executed
  obtain ⟨readAt, current, read, continued⟩ := custody.atomic.bind_inv body
  obtain ⟨same, unchanged⟩ := custody.get_inv read
  cases unchanged
  have retired : last.kernel.leaseRetired lease = true := by
    split at continued
    · exact retained_abort_retires io cache cacheFrames tentative lease valid first last receipt (custody.lift_inv continued).2
    · cases (custody.atomic.pure_inv continued).1
    · cases (custody.atomic.pure_inv continued).1
  exact (custodyFrames.leave _ _ _ left).kernel.retired lease retired

theorem abort_receipt_retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO)
    (custodyFrames : CellFrames (io .client) custody)
    (cache : Memory.Boundary AbortCacheSource.Cache ResourceState (io .client)) (cacheFrames : CellFrames (io .client) cache)
    (tentative : TentativeRegistration) (identity lease : Nat) (requests : Requests io tentative identity lease)
    (scope : AbortCacheSource.PublicationScope ResourceState tentative)
    (native : AbortCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache tentative scope (ResourceAdvance []))
    (allocationBefore initialized : ResourceState)
    (allocated : tentative.AbortCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : AbortCacheSource.Cache))) allocationBefore mutex initialized))
    (covered : tentative.AbortCell (fun mutex => ∀ current stored,
      cache.contents mutex current (some stored) → scope.covers initialized current))
    (before after : ResourceState) (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token))
    (executed : (io .client).execute tentative.abortReceipt before (.ok receipt) after) :
    after.kernel.leaseRetired lease = true := by
  apply abort_receipt_from_cache (io .client) custody custodyFrames cache cacheFrames tentative lease _ before after receipt executed
  intro current stored contents
  exact (cached_abort_retires_original_lease io partialIO custody prefixCustody cache tentative identity lease requests scope native
    allocationBefore initialized current stored allocated (covered current stored contents) contents).2

end Process.AbortRetirementSource
