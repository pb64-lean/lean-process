module

public import Process.SessionWriteCommit
public import Process.SessionOrigins
import all Process.SessionOrigins
import all Process.SessionDuplex
import all ProcessGuard.Replies

public section

namespace Process.SessionResponsePayload

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

theorem SendOrigin.payload_parses (io : MonadSemantics IO world) (descriptor : Fd) (response : Response)
    (actual : Fd) (payload : ByteArray) (offset count : USize) (before calledAt : world)
    (source : SessionOrigins.SendOrigin io descriptor response (.write .server actual payload offset count) before calledAt) :
    Process.Guard.Client.parseResponseBytes payload = .ok response.reply := by
  have same := eq_of_heq source.writer.same
  have sameBytes := (RawOperation.write.inj same).2.2.1
  obtain ⟨encoding, encoded, _⟩ := SendEffects.write_has_encoding descriptor response source.payload source.trace source.sending
  rw [sameBytes, encoded]
  exact encoding.property.2

theorem Writer.payload_parses (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory request before) :
    Process.Guard.Client.parseResponseBytes writer.payload = .ok writer.response.reply := by
  obtain ⟨encoding, encoded, _⟩ := SendEffects.write_has_encoding descriptor writer.response writer.payload writer.sendTrace writer.sending
  rw [encoded]
  exact encoding.property.2

/-- A native write payload has one decoded response, including when the write
belongs to a completed frame and to an earlier suspended-writer observation. -/
theorem same_write_same_reply (io : MonadSemantics IO world) (descriptor actual : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory request before)
    (response : Response) (readyAt calledAt : world) (offset count : USize)
    (source : SessionOrigins.SendOrigin io actual response
      (.write .server descriptor writer.payload offset count) readyAt calledAt) :
    response.reply = writer.response.reply := by
  have sourceParsed := SendOrigin.payload_parses io actual response descriptor writer.payload offset count readyAt calledAt source
  have writerParsed := Writer.payload_parses io descriptor inventory request before writer
  exact Except.ok.inj (sourceParsed.symm.trans writerParsed)

theorem registered_write_same_token (io : MonadSemantics IO world) (descriptor actual : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory request before)
    (response : Response) (readyAt calledAt : world) (offset count : USize)
    (source : SessionOrigins.SendOrigin io actual response
      (.write .server descriptor writer.payload offset count) readyAt calledAt)
    (token : RegistrationToken) (registered : writer.response.reply = .registered token) :
    response = .registered token := by
  have same := (same_write_same_reply io descriptor actual inventory request before writer response readyAt calledAt offset count source).trans registered
  cases response with
  | ok => cases same
  | release alive => cases same
  | error number => cases same
  | registered actual =>
    have sameToken := Process.Guard.Client.Reply.registered.inj same
    exact congrArg Response.registered sameToken

end Process.SessionResponsePayload
