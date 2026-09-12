module

public import Process.SessionResponseOrigin
public import Process.SessionBufferBounds
import all Process.SessionOrigins
import all Process.SessionEpochStart

public section

namespace Process.SessionCustodyOrigin

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript Process.SessionClientHistory

structure Custody {world : Type} {io : MonadSemantics IO world} {daemonPid : Pid}
    (context : SessionEpochStart.Context io daemonPid) (operation : RawOperation (SysResult USize)) (calledAt : world) where
  dispatch : ControlObservation.RequestDispatch io context.descriptor context.initial context.started
  quiet : dispatch.quiet = context.quiet
  writer : SessionWriteCommit.Writer io context.descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt
  called : writer.calledAt = calledAt
  same : operation = .write .server context.descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count)
  ordered : context.position dispatch.readAt ≤ context.last

/-- A native write serving a completed non-heartbeat request belongs to its
actual custody handler, not a receiver error or a heartbeat reply. -/
theorem non_ping_write_has_custody (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (before calledAt : world)
    (history : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state before)
    (actual : Fd) (payload : ByteArray) (offset count : USize)
    (source : SessionOrigins.RawInvokes (io .server) (receiveScript context.descriptor state) (.write .server actual payload offset count) before calledAt)
    (prior : List Packet) (current : Packet) (client : context.client = prior ++ [current]) (notPing : current.request ≠ .ping)
    (calledBeforeEnd : context.position calledAt ≤ context.last)
    (serverSent : ∀ state, context.sent context.descriptor state = view.sent serverEndpoint state)
    (token : Nat) (result : SysResult USize) (commitBefore commitAfter : world)
    (writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint calledAt)
    (committed : native.committed (.write .server actual payload offset count) token result commitBefore commitAfter)
    (fifo : (replyBytes context.client).IsPrefix (view.sent serverEndpoint commitAfter)) :
    ∃ custody : Custody context (.write .server actual payload offset count) calledAt,
      custody.dispatch.state = state ∧ custody.dispatch.before = before := by
  obtain ⟨frame⟩ := SessionResponseOrigin.receive_write_has_frame (io .server) context state before calledAt history actual payload offset count source calledBeforeEnd
  have framedBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered ControlEffects.Frames.invoke
    frame.readAt frame.origin.dispatchAt frame.origin.trace frame.origin.observed
  cases selectedControl : frame.origin.control with
  | direct response trace readyAt selected observed sender =>
    have respondingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered ControlEffects.invoke
      frame.origin.dispatchAt readyAt trace observed
    have writingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered WriteEffects.invoke
      readyAt calledAt sender.writer.trace sender.writer.observed
    have readBeforeEnd := Nat.le_trans framedBefore (Nat.le_trans respondingBefore (Nat.le_trans writingBefore calledBeforeEnd))
    have representable : sender.writer.offset < USize.size := by
      have bound := (Channel.write_invocation_prefix context.descriptor context.descriptor sender.payload sender.payload
        0 sender.writer.offset sender.writer.count sender.writer.trace sender.writer.writing).2.2.2.1
      exact Nat.lt_of_lt_of_le bound (SendEffects.written_buffer_bounded context.descriptor response sender.payload sender.trace sender.sending)
    obtain ⟨encoding, emitted, remaining, output, checked⟩ := SessionWriterBounds.SendOrigin.committed_prefix io view process clientEndpoint serverEndpoint
      native context.sent context.descriptor serverSent context.writes response _ readyAt calledAt sender token result commitBefore commitAfter
      representable writeQuiet committed
    have quiet := SessionWriterBounds.direct_frame_preserves_output_before_send (io .server) (context.sent context.descriptor) context.outputNative
      context.descriptor frame.origin.current frame.origin.selected response trace frame.origin.dispatchAt readyAt selected observed
    have parsed := SessionResponseOrigin.frame_response_has_current_request (io .server) context state before calledAt history _ frame prior current client
      readBeforeEnd response encoding readyAt quiet (view.sent serverEndpoint commitAfter) emitted remaining
      (by rw [serverSent]; exact output) checked fifo
    exact False.elim (FrameDirectSource.parsed_request_has_no_direct_send context.descriptor context.descriptor frame.origin.current
      frame.origin.selected current.request parsed notPing response trace selected)
  | custody request selected writer called same =>
    have respondingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered CustodyEffects.invoke
      frame.origin.dispatchAt writer.readyAt writer.custodyTrace writer.executed
    have writingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered WriteEffects.invoke
      writer.readyAt writer.calledAt writer.writeTrace writer.observed
    rw [called] at writingBefore
    let dispatch : ControlObservation.RequestDispatch (io .server) context.descriptor context.initial context.started := {
      state, before, readAt := frame.readAt, dispatchAt := frame.origin.dispatchAt, quiet := context.quiet, history,
      frames := frame.frames, receiveTrace := frame.trace, receiving := frame.selected, received := frame.observed,
      frameTrace := frame.origin.trace, current := frame.origin.current, selected := frame.origin.selected,
      selecting := frame.origin.selecting, framed := frame.origin.observed, command := request,
      dispatchTrace := [], dispatching := selected }
    exact ⟨⟨dispatch, rfl, writer, called, eq_of_heq same,
      Nat.le_trans framedBefore (Nat.le_trans respondingBefore (Nat.le_trans writingBefore calledBeforeEnd))⟩, rfl, rfl⟩

end Process.SessionCustodyOrigin
