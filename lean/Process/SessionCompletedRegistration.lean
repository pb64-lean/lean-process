module

public import Process.SessionCompletedResponse
public import Process.SessionCompletedFrames
public import Process.SessionResponsePayload
import all Process.SessionCompletedResponse
import all Process.SessionResponsePayload
import all ProcessGuard.ControlEffects
import all ProcessGuard.Replies

public section

namespace Process.SessionCompletedRegistration

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

theorem completed_registration_has_packet (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt →
        entry.calls action target token before calledAt)
    (descriptor : Fd) (frames : Array ByteArray) (state next : ControlEffects.State daemonPid)
    (before after calledAt : world) (actual : Fd) (payload : ByteArray) (offset count : USize) (nativeToken : Nat)
    (frame : SessionCompletedFrames.Frame io tree descriptor frames state next before after
      (.write .server actual payload offset count) nativeToken calledAt)
    (group : ProcessGroupId) (token : RegistrationToken)
    (parsed : parseRequestBytes frame.bytes = .ok (.register group))
    (responseParsed : Guard.Client.parseResponseBytes payload = .ok (.registered token)) :
    ∃ packet : SessionServerOutput.Packet,
      packet.frame = frame.bytes ∧ packet.response = .registered token ∧
      SessionServerOutput.PacketHistory io descriptor state before [packet] next after := by
  obtain ⟨custody⟩ := SessionCompletedResponse.completed_frame_has_custody io tree descriptor state next
    frame.bytes (.register group) parsed (by intro impossible; cases impossible)
    frame.invocation before after calledAt (.write .server actual payload offset count) nativeToken
    frame.returned frame.executed frame.entered frame.continued
  obtain ⟨response⟩ := SessionCompletedResponse.completed_custody_has_response io tree entry treeCalls descriptor
    state.registrations next.registrations (.register group) custody.invocation before after calledAt
    (.write .server actual payload offset count) nativeToken custody.checked custody.returned custody.entered custody.continued
  have payloadDecoded := SessionResponsePayload.SendOrigin.payload_parses io descriptor response.response actual payload offset count
    response.readyAt calledAt response.sender
  have replyEq : response.response.reply = .registered token := Except.ok.inj (payloadDecoded.symm.trans responseParsed)
  have responseEq : response.response = .registered token := by
    cases selected : response.response <;> simp_all [Response.reply]
  obtain ⟨encoding, _, _⟩ := SendEffects.write_has_encoding descriptor response.response response.sender.payload
    response.sender.trace response.sender.sending
  let packet : SessionServerOutput.Packet := ⟨frame.bytes, response.response, encoding⟩
  have stateEq : (⟨state.heartbeat, next.registrations⟩ : ControlEffects.State daemonPid) = next := by
    cases next
    exact congrArg (fun heartbeat => ControlEffects.State.mk heartbeat _) custody.heartbeat.symm
  have execution : Executes (ControlEffects.frame descriptor state frame.bytes)
      [⟨_, .custody descriptor state.registrations (.register group), custody.checked⟩] (.continue next) := by
    simp only [ControlEffects.frame, parsed, ControlEffects.request]
    apply Executes.call
    simp only [custody.continued, stateEq]
    exact .done
  have source : SessionServerOutput.FrameResponse io descriptor state next packet before after :=
    ⟨_, .custody descriptor state.registrations (.register group), custody.checked, [], before,
      execution, .nil, tree.observed custody.returned,
      ⟨rfl, next.registrations, custody.continued, response.source⟩⟩
  exact ⟨packet, rfl, responseEq, .next source .empty⟩

end Process.SessionCompletedRegistration
