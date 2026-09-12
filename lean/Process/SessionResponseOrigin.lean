module

public import Process.SessionWriterBounds
public import Process.FrameDirectSource
import all Process.SessionOrigins
import all Process.SessionEpochStart
import all Process.SessionScript
import all Process.SessionStreamLaws
import all Process.SessionEpochJournal
import all Process.SessionRequestStream
import all Process.SessionServerOutput

public section

namespace Process.SessionResponseOrigin

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript
open Process.SessionClientHistory Process.SessionStreamLaws

private def isRead : {α : Type} → RawOperation α → Bool
  | _, .read _ _ _ => true
  | _, .write _ _ _ _ _ => false

structure Frames (io : MonadSemantics IO world) (descriptor : Fd)
    (state : ControlEffects.Receive.State daemonPid) (operation : RawOperation α) (before calledAt : world) where
  frames : Array ByteArray
  trace : List (Event (ControlEffects.Receive.Operation daemonPid))
  readAt : world
  selected : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
    (ControlEffects.Receive.program descriptor state) trace
  observed : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
    io.execute (ControlEffects.Receive.invoke operation) first result last) before trace readAt
  origin : SessionOrigins.FramesOrigin io descriptor state.control frames 0 operation readAt calledAt

/-- Checked client requests cannot reach a receiver-level error response.
Any captured response write is inside an actual parsed-frame handler. -/
theorem receive_write_has_frame (io : MonadSemantics IO world) (context : SessionEpochStart.Context io daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (before calledAt : world)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (actual : Fd) (payload : ByteArray) (offset count : USize)
    (source : SessionOrigins.RawInvokes io (receiveScript context.descriptor state) (.write .server actual payload offset count) before calledAt)
    (ordered : context.position calledAt ≤ context.last) :
    Nonempty (Frames io context.descriptor state (.write .server actual payload offset count) before calledAt) := by
  obtain ⟨origin⟩ := SessionOrigins.receive_origin io context.descriptor state _ before calledAt source
  cases origin with
  | read actual maximum trace selected observed same =>
    have impossible := congrArg (fun call : Sigma RawOperation => isRead call.2) same
    change false = true at impossible
    cases impossible
  | frames frames trace readAt selected observed origin => exact ⟨⟨frames, trace, readAt, selected, observed, origin⟩⟩
  | direct actual response trace readyAt selected observed sender =>
    obtain ⟨same, full | ⟨chunk, handled, _, invalid, _, sourceTrace⟩⟩ :=
      FrameDirectSource.receive_send_has_read_or_full_buffer context.descriptor actual state response trace selected
    · obtain ⟨bytes, completed, _, delivered, _, _, _, _⟩ := SessionServerOutput.input_history_journals io context.runtime
        context.sent context.received context.writes context.reads context.descriptor context.outputNative context.inputNative
        context.quiet context.silent context.initial state context.started before history
      rw [context.empty] at delivered
      have bounded := FrameDirectSource.delivered_pending_size_bound bytes state.framer completed delivered
      omega
    · rw [sourceTrace] at observed
      cases observed with
      | cons read rest =>
        cases rest with
        | cons dispatched done =>
          cases done
          have readyBefore := SessionWriterBounds.observations_ordered io context.position context.ioOrdered WriteEffects.invoke
            readyAt calledAt sender.writer.trace sender.writer.observed
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid, _, _, _⟩ :=
            SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
              context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial state
              context.started before _ context.empty context.sentEmpty context.receivedEmpty history chunk _ read
              context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
              context.client context.source context.clientSentEmpty context.clientReceivedEmpty
              (Nat.le_trans (context.ioOrdered dispatched) (Nat.le_trans readyBefore ordered)) (context.inputFifo _) (context.outputFifo _)
          exact False.elim (invalid valid)

theorem frame_response_has_current_request (io : MonadSemantics IO world) (context : SessionEpochStart.Context io daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (before calledAt : world)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (operation : RawOperation α) (frame : Frames io context.descriptor state operation before calledAt)
    (prior : List Packet) (current : Packet) (client : context.client = prior ++ [current])
    (ordered : context.position frame.readAt ≤ context.last)
    (response : Response) (encoding : Response.Encoding response) (readyAt : world)
    (quiet : context.sent context.descriptor readyAt = context.sent context.descriptor frame.origin.dispatchAt)
    (produced emitted remaining : List UInt8)
    (nativeOutput : produced = context.sent context.descriptor readyAt ++ emitted)
    (checkedWrite : emitted ++ remaining = encoding.val.toList)
    (fifo : (replyBytes context.client).IsPrefix produced) :
    parseRequestBytes frame.origin.selected = .ok current.request := by
  obtain ⟨_, _, chunk, _, framesEq, traceEq⟩ := ControlEffects.Receive.frames_invocation_source context.descriptor context.descriptor state
    state.control frame.frames frame.trace frame.selected
  have observed := frame.observed
  rw [traceEq] at observed
  cases observed with
  | cons read done =>
    cases done
    obtain ⟨bytesBefore, old, earlier, completed, delivered, supplied, _, output, input, bounded, replies, requests,
        valid, one, lower, upper⟩ :=
      SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
        context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial state
        context.started before frame.readAt context.empty context.sentEmpty context.receivedEmpty history chunk _ read
        context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
        context.client context.source context.clientSentEmpty context.clientReceivedEmpty ordered (context.inputFifo _) (context.outputFifo _)
    obtain ⟨within, _, _, selected, _, dispatched⟩ := SessionServerOutput.frames_prefix_appends_packets io context.runtime context.sent context.writes
      context.descriptor context.outputNative frame.frames (0, state.control) frame.origin.trace
      (.dispatch context.descriptor frame.origin.current frame.origin.selected) frame.readAt frame.origin.dispatchAt
      frame.origin.selecting frame.origin.observed
    obtain ⟨_, _, element⟩ := selected
    have indexBound : within.length < (state.framer.feed chunk).frames.size := by
      simpa only [Nat.zero_add, framesEq] using (Array.getElem_of_getElem? element).choose
    have noWithin : within = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [noWithin, List.flatMap_nil, List.append_nil] at dispatched
    have member : frame.origin.selected ∈ (state.framer.feed chunk).frames := by
      rw [← framesEq]
      exact Array.mem_of_getElem? element
    obtain ⟨enough, oldCount, _, exhausted, _, _⟩ := SessionReadBounds.request_read_exhausts context.client earlier completed bounded
      bytesBefore chunk state.framer old delivered supplied requests replies (by omega)
    have earlierCount : earlier.length = completed := by
      simpa only [List.length_map, Array.length_toList, oldCount] using congrArg List.length supplied
    have readyOutput := quiet.trans (dispatched.trans output)
    let last := SessionStreamLaws.responseWord response encoding
    have producerPrefix : produced.IsPrefix (bytes ((earlier.map SessionReadBounds.responseWord) ++ [last])) := by
      refine ⟨remaining, ?_⟩
      rw [nativeOutput, readyOutput, List.append_assoc, checkedWrite]
      simp only [bytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← bytes, SessionReadBounds.response_bytes]
      rfl
    have count := responseCode.count_le (context.client.map packetResponse)
      ((earlier.map SessionReadBounds.responseWord) ++ [last])
      (by rw [SessionReadBounds.client_response_bytes]; exact fifo.trans producerPrefix)
    simp only [List.length_map, List.length_append, List.length_singleton, earlierCount] at count
    have finalCount : completed + 1 = context.client.length := by omega
    have priorCount : completed = prior.length := by
      rw [client, List.length_append, List.length_singleton] at finalCount
      omega
    rw [finalCount, List.take_length, client] at exhausted
    exact (SessionRequestStream.current_packet_frame_parses prior current bytesBefore chunk state.framer old
      delivered exhausted (oldCount.trans priorCount) frame.origin.selected member).2

end Process.SessionResponseOrigin
