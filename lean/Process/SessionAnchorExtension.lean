module

public import Process.SessionEpochStart
import all Process.SessionEpochStart
import all Process.SessionReadBounds
import all Process.SessionEpochJournal
import all Process.SessionRequestStream
import all Process.SessionServerOutput

public section

namespace Process.SessionAnchorExtension

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory Process.SessionEpochStart

variable {world : Type} {io : MonadSemantics IO world} {daemonPid : Pid}

/-- Extending an actual receive history keeps an epoch start downstream of the
same admitted registration, including reads that have not completed a frame. -/
theorem extend_anchor (context : Context io daemonPid)
    (admission initial state : ControlEffects.Receive.State daemonPid) (admitted started before : world)
    (initialCount : Nat) (initialBound : initialCount ≤ context.client.length)
    (initialAnchor : Anchor context initial started initialCount)
    (origin : ChannelEpoch.InputHistory io context.descriptor context.quiet admission admitted initialAnchor.initial initialAnchor.started)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet initial started state before)
    (bounded : context.position before ≤ context.last) :
    ∃ count, count ≤ context.client.length ∧ ∃ anchor : Anchor context state before count,
      ChannelEpoch.InputHistory io context.descriptor context.quiet admission admitted anchor.initial anchor.started := by
  induction history with
  | initial => exact ⟨initialCount, initialBound, initialAnchor, origin⟩
  | consumed returned previous ran success ih =>
    obtain ⟨count, countBound, anchor, inherited⟩ := ih (Nat.le_trans (context.ioOrdered ran) bounded)
    have global := ChannelEpoch.InputHistory.append io context.descriptor context.quiet _ _ _ _ _ _ anchor.earlier anchor.following
    have suffix := ChannelEpoch.InputHistory.append io context.descriptor context.quiet _ _ _ _ _ _ inherited anchor.following
    rcases ChannelEpoch.receive_io_framing io context.descriptor _ _ _ _ returned success ran with
      ⟨same, interrupted⟩ | ⟨chunk, readAt, handled, _, valid, nextFrame, continued, read, dispatched⟩
    · cases same
      exact ⟨count, countBound, ⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
        .consumed returned anchor.following ran success, anchor.packets, anchor.counted,
        (context.outputNative.read interrupted).trans anchor.output⟩, inherited⟩
    · obtain ⟨packets, supplied, source, emitted⟩ := SessionServerOutput.frames_appends_packets io context.runtime context.sent context.writes
        context.descriptor context.outputNative _ 0 _ _ _ _ handled continued dispatched
      simp only [List.drop_zero] at supplied
      by_cases noPackets : packets = []
      · have unchanged := emitted
        rw [noPackets, List.flatMap_nil, List.append_nil, context.outputNative.read read] at unchanged
        exact ⟨count, countBound, ⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
          .consumed returned anchor.following ran success, anchor.packets, anchor.counted, unchanged.trans anchor.output⟩, inherited⟩
      · obtain ⟨bytes, old, earlier, completed, delivered, earlierFrames, _, output, input, completeBound, replyBound,
            requestBound, _, _, _, _⟩ :=
          SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
            context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial _ context.started _ readAt
            context.empty context.sentEmpty context.receivedEmpty global chunk _ read
            context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
            context.client context.source context.clientSentEmpty context.clientReceivedEmpty
            (Nat.le_trans (context.ioOrdered dispatched) bounded) (context.inputFifo _) (context.outputFifo _)
        have frameNonempty : (List.map SessionServerOutput.Packet.frame packets).length ≠ 0 := by
          intro zero
          exact noPackets (List.eq_nil_of_length_eq_zero (by simpa only [List.length_map] using zero))
        rw [supplied, Array.length_toList] at frameNonempty
        obtain ⟨enough, oldCount, currentCount, consumed, empty, _⟩ :=
          SessionReadBounds.request_read_exhausts context.client earlier completed completeBound bytes chunk _ old delivered earlierFrames
            requestBound replyBound frameNonempty
        have packetCount : packets.length = 1 := by
          simpa only [List.length_map, Array.length_toList, currentCount] using congrArg List.length supplied
        have earlierCount : earlier.length = completed := by
          simpa only [List.length_map, Array.length_toList, oldCount] using congrArg List.length earlierFrames
        have receivedAfter := ControlObservation.frames_preserve io context.runtime (context.received context.descriptor)
          context.inputNative context.descriptor _ _ 0 _ _ handled dispatched
        refine ⟨completed + 1, by omega, ⟨_, _, nextFrame.trans empty, ?_, .consumed returned global ran success,
          .initial, earlier ++ packets, by simp only [List.length_append, earlierCount, packetCount], ?_⟩,
          .consumed returned suffix ran success⟩
        · rw [receivedAfter, input, consumed]
          simp only [SessionRequestStream.wire, Channel.bytes_toList]
        · rw [emitted, output, List.flatMap_append]
  | ambient previous activity ih =>
    obtain ⟨count, countBound, anchor, inherited⟩ := ih (Nat.le_trans (context.quietOrdered activity) bounded)
    exact ⟨count, countBound, ⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
      .ambient anchor.following activity, anchor.packets, anchor.counted,
      (context.silent _ _ activity).1.trans anchor.output⟩, inherited⟩

end Process.SessionAnchorExtension
