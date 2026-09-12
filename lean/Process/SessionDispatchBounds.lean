module

public import Process.SessionWriterBounds
import all Process.SessionEpochStart
import all Process.SessionReadBounds
import all Process.SessionEpochJournal
import all Process.SessionStreamLaws

public section

namespace Process.SessionDispatchBounds

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory Process.SessionStreamLaws

theorem server_packet_count_eq (first second : List SessionServerOutput.Packet)
    (same : first.flatMap SessionServerOutput.Packet.bytes = second.flatMap SessionServerOutput.Packet.bytes) : first.length = second.length := by
  have words : bytes (first.map SessionReadBounds.responseWord) = bytes (second.map SessionReadBounds.responseWord) := by
    simpa only [SessionReadBounds.response_bytes] using same
  have forward := responseCode.count_le (first.map SessionReadBounds.responseWord) (second.map SessionReadBounds.responseWord)
    (by rw [words]; exact List.prefix_rfl)
  have backward := responseCode.count_le (second.map SessionReadBounds.responseWord) (first.map SessionReadBounds.responseWord)
    (by rw [words]; exact List.prefix_rfl)
  simp only [List.length_map] at forward backward
  omega

/-- The final checked client response fixes the index of its original server
dispatch. Both byte baselines come from initialized source histories. -/
theorem dispatch_has_epoch_boundaries (io : MonadSemantics IO world) (context : SessionEpochStart.Context io daemonPid)
    (dispatch : ControlObservation.RequestDispatch io context.descriptor context.initial context.started)
    (sameQuiet : dispatch.quiet = context.quiet)
    (writer : SessionWriteCommit.Writer io context.descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (ordered : context.position dispatch.readAt ≤ context.last)
    (encoding : Response.Encoding writer.response) (produced emitted remaining : List UInt8)
    (nativeOutput : produced = context.sent context.descriptor writer.readyAt ++ emitted)
    (checkedWrite : emitted ++ remaining = encoding.val.toList)
    (fifo : (replyBytes context.client).IsPrefix produced) :
    ∃ count, count + 1 = context.client.length ∧
      ∃ _anchor : SessionEpochStart.Anchor context dispatch.state dispatch.before count,
        context.sent context.descriptor writer.readyAt = replyBytes (context.client.take count) := by
  have history := dispatch.history
  rw [sameQuiet] at history
  obtain ⟨chunk, frames, read⟩ := SessionWriterBounds.dispatch_read io context.descriptor context.initial context.started dispatch
  obtain ⟨bytesBefore, old, earlier, completed, delivered, supplied, _, output, input, bounded, replies, requests,
      valid, one, lower, upper⟩ :=
    SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
      context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial dispatch.state
      context.started dispatch.before dispatch.readAt context.empty context.sentEmpty context.receivedEmpty history chunk _ read
      context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
      context.client context.source context.clientSentEmpty context.clientReceivedEmpty ordered (context.inputFifo _) (context.outputFifo _)
  obtain ⟨frameCount, dispatched⟩ := SessionWriterBounds.dispatch_first io context.runtime context.sent context.writes context.descriptor
    context.outputNative context.initial context.started dispatch (by rw [frames]; exact one)
  have nonempty : (dispatch.state.framer.feed chunk).frames.size ≠ 0 := by rw [← frames, frameCount]; decide
  obtain ⟨enough, oldCount, _, exhausted, empty, responsePrefix⟩ :=
    SessionReadBounds.request_read_exhausts context.client earlier completed bounded bytesBefore chunk dispatch.state.framer old
      delivered supplied requests replies nonempty
  have earlierCount : earlier.length = completed := by
    simpa only [List.length_map, Array.length_toList, oldCount] using congrArg List.length supplied
  have ready := SessionWriterBounds.Writer.preserves_output_before_send io (context.sent context.descriptor)
    context.outputNative context.descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt writer
  have readyOutput : context.sent context.descriptor writer.readyAt = earlier.flatMap SessionServerOutput.Packet.bytes :=
    ready.trans (dispatched.trans output)
  let last := SessionStreamLaws.responseWord writer.response encoding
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
  obtain ⟨anchorCount, _, ⟨anchor⟩⟩ := SessionEpochStart.history_has_anchor context dispatch.state dispatch.before history
    (Nat.le_trans (context.ioOrdered read) ordered)
  have sameBytes : anchor.packets.flatMap SessionServerOutput.Packet.bytes = earlier.flatMap SessionServerOutput.Packet.bytes := by
    rw [← anchor.output, ← output, context.outputNative.read read]
  have sameCount := server_packet_count_eq anchor.packets earlier sameBytes
  rw [anchor.counted, earlierCount] at sameCount
  subst anchorCount
  exact ⟨completed, finalCount, anchor, readyOutput.trans responsePrefix⟩

end Process.SessionDispatchBounds
