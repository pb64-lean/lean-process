module

public import Process.SessionReadBounds
import all Process.SessionReadBounds
import all Process.SessionEpochJournal
import all Process.SessionRequestStream
import all Process.SessionServerOutput

public section

namespace Process.SessionEpochStart

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory

/-- Primitive journal observations and a complete initialized client history.
The FIFO fields concern all native worlds, not individual protocol epochs. -/
structure Context (io : MonadSemantics IO world) (daemonPid : Pid) where
  runtime : Machine.LoopBoundary io
  sent : Fd → world → List UInt8
  received : Fd → world → List UInt8
  descriptor : Fd
  writes : Channel.WriteJournalBoundary io sent
  reads : ControlObservation.ReadJournalBoundary io received
  outputNative : SessionServerOutput.SilentNative io (sent descriptor)
  inputNative : ControlObservation.Native io (received descriptor)
  quiet : world → world → Prop
  silent : ∀ before after, quiet before after → sent descriptor after = sent descriptor before ∧ received descriptor after = received descriptor before
  initial : ControlEffects.Receive.State daemonPid
  started : world
  empty : initial.framer = Framer.empty
  sentEmpty : sent descriptor started = []
  receivedEmpty : received descriptor started = []
  position : world → Nat
  ioOrdered : ∀ {α} {action : IO α} {before after result}, io.execute action before result after → position before ≤ position after
  quietOrdered : ∀ {before after}, quiet before after → position before ≤ position after
  clientSent : Nat → List UInt8
  clientReceived : Nat → List UInt8
  sentMonotone : ∀ first last, first ≤ last → (clientSent first).IsPrefix (clientSent last)
  receivedMonotone : ∀ first last, first ≤ last → (clientReceived first).IsPrefix (clientReceived last)
  first : Nat
  last : Nat
  client : List Packet
  source : SessionClientCuts.Packets clientSent clientReceived first client last
  clientSentEmpty : clientSent first = []
  clientReceivedEmpty : clientReceived first = []
  inputFifo : ∀ state, (received descriptor state).IsPrefix (clientSent (position state))
  outputFifo : ∀ state, (clientReceived (position state)).IsPrefix (sent descriptor state)

variable {world : Type} {io : MonadSemantics IO world} {daemonPid : Pid}

structure Anchor (context : Context io daemonPid) (state : ControlEffects.Receive.State daemonPid) (before : world) (count : Nat) where
  initial : ControlEffects.Receive.State daemonPid
  started : world
  empty : initial.framer = Framer.empty
  consumed : context.received context.descriptor started = requestBytes (context.client.take count)
  earlier : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started initial started
  following : ChannelEpoch.InputHistory io context.descriptor context.quiet initial started state before
  packets : List SessionServerOutput.Packet
  counted : packets.length = count
  output : context.sent context.descriptor before = packets.flatMap SessionServerOutput.Packet.bytes

/-- Every live source receive history has an actual empty-framer epoch start.
Reads producing no frame retain that start; a delivered request resets it. -/
theorem history_has_anchor (context : Context io daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (before : world)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position before ≤ context.last) :
    ∃ count, count ≤ context.client.length ∧ Nonempty (Anchor context state before count) := by
  induction history with
  | initial =>
    refine ⟨0, Nat.zero_le _, ⟨⟨context.initial, context.started, context.empty, ?_, .initial, .initial, [], rfl, ?_⟩⟩⟩
    · simpa only [List.take_zero, requestBytes, List.flatMap_nil] using context.receivedEmpty
    · simpa only [List.flatMap_nil] using context.sentEmpty
  | consumed returned previous ran success ih =>
    obtain ⟨count, countBound, ⟨anchor⟩⟩ := ih (Nat.le_trans (context.ioOrdered ran) bounded)
    rcases ChannelEpoch.receive_io_framing io context.descriptor _ _ _ _ returned success ran with
      ⟨same, interrupted⟩ | ⟨chunk, readAt, handled, _, valid, nextFrame, continued, read, dispatched⟩
    · cases same
      exact ⟨count, countBound, ⟨⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
        .consumed returned anchor.following ran success, anchor.packets, anchor.counted,
        (context.outputNative.read interrupted).trans anchor.output⟩⟩⟩
    · obtain ⟨packets, supplied, source, emitted⟩ := SessionServerOutput.frames_appends_packets io context.runtime context.sent context.writes
        context.descriptor context.outputNative _ 0 _ _ _ _ handled continued dispatched
      simp only [List.drop_zero] at supplied
      by_cases noPackets : packets = []
      · have unchanged := emitted
        rw [noPackets, List.flatMap_nil, List.append_nil, context.outputNative.read read] at unchanged
        exact ⟨count, countBound, ⟨⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
          .consumed returned anchor.following ran success, anchor.packets, anchor.counted, unchanged.trans anchor.output⟩⟩⟩
      · obtain ⟨bytes, old, earlier, completed, delivered, earlierFrames, _, output, input, completeBound, replyBound,
            requestBound, _, _, _, _⟩ :=
          SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
            context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial _ context.started _ readAt
            context.empty context.sentEmpty context.receivedEmpty previous chunk _ read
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
        refine ⟨completed + 1, by omega, ⟨⟨_, _, nextFrame.trans empty, ?_, .consumed returned previous ran success,
          .initial, earlier ++ packets, by simp only [List.length_append, earlierCount, packetCount], ?_⟩⟩⟩
        · rw [receivedAfter, input, consumed]
          simp only [SessionRequestStream.wire, Channel.bytes_toList]
        · rw [emitted, output, List.flatMap_append]
  | ambient previous activity ih =>
    obtain ⟨count, countBound, ⟨anchor⟩⟩ := ih (Nat.le_trans (context.quietOrdered activity) bounded)
    exact ⟨count, countBound, ⟨⟨anchor.initial, anchor.started, anchor.empty, anchor.consumed, anchor.earlier,
      .ambient anchor.following activity, anchor.packets, anchor.counted,
      (context.silent _ _ activity).1.trans anchor.output⟩⟩⟩

end Process.SessionEpochStart
