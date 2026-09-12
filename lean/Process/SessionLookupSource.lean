module

public import Process.SessionCompletedFrames
public import Process.GateTransportSource
import all Process.RegistrySource
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects
import all ProcessGuard.Replies
import all Process.Guard.Client

public section

namespace Process.SessionLookupSource

open Process.Effect Process.Settlement ProcessGuard ProcessGuard.Posix Process.SessionDuplex
open Process.GateTransportSource

theorem completed_frame_advances_inventory (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd) (frames : Array ByteArray)
    (initial next : ControlEffects.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedFrames.Frame io tree descriptor frames initial next before after operation token calledAt) :
    RegistrySource.Forward initial.registrations next.registrations := by
  obtain ⟨trace, executed⟩ := source.returned.property
  rw [source.continued] at executed
  exact RegistrySource.frame_advances_inventory descriptor initial source.bytes trace (.continue next) executed

theorem completed_frame_advances_frontier (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd) (frames : Array ByteArray)
    (initial next : ControlEffects.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedFrames.Frame io tree descriptor frames initial next before after operation token calledAt) :
    initial.registrations.nextRegistrationToken ≤ next.registrations.nextRegistrationToken :=
  (completed_frame_advances_inventory io tree descriptor frames initial next before after operation token calledAt source).frontier _ _

theorem confirm_exchange_has_lookup (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.confirm token) .acknowledged started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.confirm token) .acknowledged started finished body daemonPid) :
    ∃ entry, exchange.dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨_, next, entry, _, lookup, _⟩ := confirm_body_has_authority io client transport token started finished body daemonPid exchange
  exact ⟨entry, lookup⟩

theorem abort_exchange_has_lookup (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.abort token) .acknowledged started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.abort token) .acknowledged started finished body daemonPid) :
    ∃ entry, exchange.dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨command, accepted⟩ := exchange_matches_body io client transport (.abort token) .acknowledged started finished body daemonPid exchange
  have response : exchange.writer.response = .ok := by
    cases selected : exchange.writer.response <;> simp_all [Guard.Client.Client.checkReply, Response.reply]
  have responding : InvokesWhere (CustodyEffects.Operation.Sends exchange.descriptor .ok)
      (CustodyEffects.program exchange.descriptor exchange.dispatch.current.registrations (.abort token))
      exchange.writer.custodyTrace := by simpa only [command, response] using exchange.writer.responding
  obtain ⟨returned, next, succeeded, _⟩ := CustodyEffects.abort_send_exact exchange.descriptor
    exchange.dispatch.current.registrations token exchange.writer.custodyTrace responding
  obtain ⟨trace, executed⟩ := returned.property
  rw [succeeded] at executed
  obtain ⟨entry, lookup, _, _, _⟩ := AdmissionEffects.abort_success_retires_tentative
    exchange.dispatch.current.registrations next token trace executed
  exact ⟨entry, lookup⟩

theorem release_exchange_has_lookup (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client) (token : RegistrationToken)
    (started finished : ResourceState)
    (body : Body (io .client) transport.memory client (.release token) (.release false) started finished)
    (daemonPid : Pid) (exchange : Exchange io client transport (.release token) (.release false) started finished body daemonPid) :
    ∃ entry, exchange.dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨command, accepted⟩ := exchange_matches_body io client transport (.release token) (.release false) started finished body daemonPid exchange
  have reply := (Guard.Client.Client.checkReply_release_exact token exchange.writer.response.reply false).mp accepted
  have response : exchange.writer.response = .release false := by
    cases selected : exchange.writer.response <;> simp_all [Response.reply]
  have responding : InvokesWhere (CustodyEffects.Operation.Sends exchange.descriptor (.release false))
      (CustodyEffects.program exchange.descriptor exchange.dispatch.current.registrations (.release token))
      exchange.writer.custodyTrace := by simpa only [command, response] using exchange.writer.responding
  obtain ⟨next, trace, executed⟩ := CustodyEffects.release_send_retires exchange.descriptor
    exchange.dispatch.current.registrations token exchange.writer.custodyTrace responding
  obtain ⟨entry, lookup, _, _, _⟩ := GroupEffects.release_success_settles_exact_entry
    exchange.dispatch.current.registrations next token trace executed
  exact ⟨entry, lookup⟩

end Process.SessionLookupSource
