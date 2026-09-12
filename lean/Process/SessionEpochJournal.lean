module

public import Process.SessionClientHistory
public import Process.ControlObservation
import all Process.SessionClientHistory
import all Process.Guard.Client

public section

namespace Process.SessionClientHistory

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

theorem Epoch.encoding (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after) :
    Nonempty (Request.Encoding request) := by
  have invoked := epoch.invoked
  unfold RequestEffects.program at invoked
  split at invoked
  · cases invoked
  · rename_i encoding checked
    exact ⟨encoding⟩

theorem Epoch.emits_request (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (request : Request) (reads : Channel.ReadFrameBoundary io (journal descriptor))
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after) :
    journal descriptor after.1 = journal descriptor before.1 ++ request.encode.toList := by
  obtain ⟨writtenAt, written, read⟩ := epoch.io_sequence io descriptor request before after
  have output := Channel.writeAll_io_appends_journal io runtime journal writes descriptor
    request.encode before.1 writtenAt written
  have unchanged := Channel.read_io_preserves_observation io runtime (journal descriptor) reads descriptor
    writtenAt after.1 epoch.settlement.received read
  exact unchanged.trans output

/-- Reply parsing exhausts one checked response even when the ready publication
has not returned or the public request was rejected by the server. -/
theorem Epoch.matches_response (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (reads : Channel.ReadJournalBoundary io journal)
    (descriptor : Fd) (request : Request) (writes : Channel.WriteFrameBoundary io (journal descriptor))
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after)
    (produced emitted notEmitted : List UInt8) (response : Response) (encoding : Response.Encoding response)
    (fifo : (journal descriptor after.1).IsPrefix produced)
    (producer : produced = journal descriptor before.1 ++ emitted)
    (checkedPrefix : emitted ++ notEmitted = encoding.val.toList) :
    epoch.settlement.reply = response.reply ∧
      journal descriptor after.1 = journal descriptor before.1 ++ encoding.val.toList ∧
      produced = journal descriptor after.1 ∧ notEmitted = [] := by
  obtain ⟨writtenAt, written, read⟩ := epoch.io_sequence io descriptor request before after
  have preserved := Channel.writeAll_preserves_observation io runtime (journal descriptor) writes descriptor
    request.encode before.1 writtenAt written
  exact Channel.read_io_from_written_prefix io runtime journal reads descriptor writtenAt after.1
    (journal descriptor before.1) produced emitted notEmitted response encoding preserved fifo producer checkedPrefix
    epoch.settlement.received epoch.settlement.reply epoch.settlement.value read

theorem Epoch.reaches_dispatch (clientIO serverIO : MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary clientIO) (serverRuntime : Machine.LoopBoundary serverIO)
    (sent received : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary clientIO sent)
    (clientDescriptor : Fd) (request : Request)
    (clientReads : Channel.ReadFrameBoundary clientIO (sent clientDescriptor))
    (before after : world × ProtocolState) (epoch : Epoch clientIO clientDescriptor request before after)
    (descriptor : Fd) (reads : ControlObservation.ReadJournalBoundary serverIO received)
    (native : ControlObservation.Native serverIO (received descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty)
    (dispatch : ControlObservation.RequestDispatch serverIO descriptor initial started)
    (silent : ∀ before after, dispatch.quiet before after → received descriptor after = received descriptor before)
    (baseline : received descriptor started = sent clientDescriptor before.1)
    (fifo : (received descriptor dispatch.readAt).IsPrefix (sent clientDescriptor after.1)) :
    dispatch.command = request ∧ received descriptor dispatch.dispatchAt = sent clientDescriptor after.1 ∧
      Nonempty (ChannelEpoch.FramedCommand request.encode descriptor dispatch.current dispatch.command) := by
  obtain ⟨encoding⟩ := epoch.encoding clientIO clientDescriptor request before after
  have output := epoch.emits_request clientIO clientRuntime sent writes clientDescriptor request clientReads before after
  rw [output, ← baseline] at fifo
  obtain ⟨origin, _, _, same, input⟩ := dispatch.refines serverIO serverRuntime received descriptor
    reads native initial started empty request encoding silent fifo
  exact ⟨same, by rw [input, baseline, output], ⟨origin⟩⟩

/-- One original client epoch, with the bytes accepted by its actual reader. -/
structure Packet where
  request : Request
  encoding : Request.Encoding request
  bytes : List UInt8
  reply : Reply
  parsed : ResponseAccumulator.empty.parse bytes = .ok reply
  accepted : (∃ result, checkReply request reply = .ok result) ∨
    ∃ rejected error, checkReply request reply = .error (.rejected rejected error)

def requestBytes (packets : List Packet) : List UInt8 := packets.flatMap (fun packet => packet.request.encode.toList)

def replyBytes (packets : List Packet) : List UInt8 := packets.flatMap Packet.bytes

theorem Epoch.journals (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent received : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary io sent) (reads : Channel.ReadJournalBoundary io received)
    (descriptor : Fd) (request : Request)
    (writeFrames : Channel.WriteFrameBoundary io (received descriptor))
    (readFrames : Channel.ReadFrameBoundary io (sent descriptor))
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after) :
    ∃ packet : Packet, packet.request = request ∧
      sent descriptor after.1 = sent descriptor before.1 ++ packet.request.encode.toList ∧
      received descriptor after.1 = received descriptor before.1 ++ packet.bytes := by
  obtain ⟨encoding⟩ := epoch.encoding io descriptor request before after
  obtain ⟨writtenAt, written, read⟩ := epoch.io_sequence io descriptor request before after
  have quiet := Channel.writeAll_preserves_observation io runtime (received descriptor) writeFrames descriptor
    request.encode before.1 writtenAt written
  obtain ⟨bytes, observed, parsed⟩ := Channel.read_io_appends_journal io runtime received reads descriptor
    writtenAt after.1 epoch.settlement.received epoch.settlement.reply epoch.settlement.value read
  refine ⟨⟨request, encoding, bytes, epoch.settlement.reply, parsed, epoch.settlement.accepted⟩, rfl,
    epoch.emits_request io runtime sent writes descriptor request readFrames before after, ?_⟩
  exact observed.trans (congrArg (· ++ bytes) quiet)

/-- Initialized serial source histories produce equally many complete request
and reply packets. This includes failed calls whose settlement was published. -/
theorem ReadyHistory.journals (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent received : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary io sent) (reads : Channel.ReadJournalBoundary io received)
    (descriptor : Fd)
    (writeFrames : Channel.WriteFrameBoundary io (received descriptor))
    (readFrames : Channel.ReadFrameBoundary io (sent descriptor))
    (interference : world → world → Prop)
    (ambient : ∀ before after, interference before after →
      sent descriptor after = sent descriptor before ∧ received descriptor after = received descriptor before)
    (before after : world × ProtocolState) (count : Nat)
    (history : ReadyHistory io descriptor interference before count after) :
    ∃ packets : List Packet, packets.length = count ∧
      sent descriptor after.1 = sent descriptor before.1 ++ requestBytes packets ∧
      received descriptor after.1 = received descriptor before.1 ++ replyBytes packets := by
  induction history with
  | initial => exact ⟨[], rfl, by simp [requestBytes], by simp [replyBytes]⟩
  | epoch history epoch ih =>
    obtain ⟨packets, counted, sentBefore, receivedBefore⟩ := ih
    obtain ⟨packet, same, sentAfter, receivedAfter⟩ :=
      epoch.journals io runtime sent received writes reads descriptor _ writeFrames readFrames _ _
    rw [sentBefore] at sentAfter
    rw [receivedBefore] at receivedAfter
    refine ⟨packets ++ [packet], by simp only [List.length_append, List.length_singleton, counted], ?_, ?_⟩
    · simpa only [requestBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← List.append_assoc] using sentAfter
    · simpa only [replyBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ← List.append_assoc] using receivedAfter
  | ambient history changed ih =>
    obtain ⟨packets, counted, sentBefore, receivedBefore⟩ := ih
    obtain ⟨sentAfter, receivedAfter⟩ := ambient _ _ changed
    exact ⟨packets, counted, sentAfter.trans sentBefore, receivedAfter.trans receivedBefore⟩

end Process.SessionClientHistory
