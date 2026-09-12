module

public import Process.SessionCompletedBounds
public import Process.SessionCompletedFrames
import all Process.SessionEpochStart
import all Process.SessionReadBounds
import all Process.SessionRequestStream
import all Process.SessionServerOutput

public section

namespace Process.SessionCompletedAnchor

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionClientHistory

/-- A completed one-request receive is itself the next empty-framer epoch
anchor. Its registry and world are the actual receive's returned values. -/
theorem completed_receive_starts_epoch (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (context : SessionEpochStart.Context io daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedReceive.Frames io tree context.descriptor state next before after operation token calledAt)
    (frame : SessionCompletedFrames.Frame io tree context.descriptor (state.framer.feed source.bytes).frames
      state.control next.control source.readAt after operation token calledAt)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program context.descriptor state))
    (executed : io.execute (ControlEffects.Receive.run context.descriptor state) before received after)
    (continued : received.val = .consumed next) :
    ∃ (count : Nat) (present : count < context.client.length),
      frame.bytes = context.client[count].encoding.frame ∧
      parseRequestBytes frame.bytes = .ok context.client[count].request ∧
      ∃ anchor : SessionEpochStart.Anchor context next after (count + 1),
        anchor.initial = next ∧ anchor.started = after ∧
        ChannelEpoch.InputHistory io context.descriptor context.quiet next after anchor.initial anchor.started := by
  obtain ⟨bytes, old, previousPackets, count, delivered, previousFrames, _, previousOutput, input, countBound,
      replyBound, requestBound, _, _, _, _⟩ :=
    SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
      context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial state
      context.started before source.readAt context.empty context.sentEmpty context.receivedEmpty history source.bytes _ source.read
      context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
      context.client context.source context.clientSentEmpty context.clientReceivedEmpty bounded (context.inputFifo _) (context.outputFifo _)
  obtain ⟨present, oldCount, currentCount, consumed, empty, _⟩ := SessionReadBounds.request_read_exhausts
    context.client previousPackets count countBound bytes source.bytes state.framer old delivered previousFrames
      requestBound replyBound (by rw [frame.size]; decide)
  obtain ⟨packets, supplied, _, emitted⟩ := SessionServerOutput.frames_appends_packets io context.runtime context.sent context.writes
    context.descriptor context.outputNative _ 0 state.control next.control source.readAt after source.handled source.continued (tree.observed source.returned)
  simp only [List.drop_zero] at supplied
  have packetCount : packets.length = 1 := by
    simpa only [List.length_map, Array.length_toList, currentCount] using congrArg List.length supplied
  have previousCount : previousPackets.length = count := by
    simpa only [List.length_map, Array.length_toList, oldCount] using congrArg List.length previousFrames
  have receivedAfter := ControlObservation.frames_preserve io context.runtime (context.received context.descriptor)
    context.inputNative context.descriptor state.control _ 0 source.readAt after source.handled (tree.observed source.returned)
  have joined : bytes ++ source.bytes = SessionRequestStream.wire (context.client.take count ++ [context.client[count]]) := by
    simpa only [List.take_succ_eq_append_getElem present] using consumed
  have selected := SessionRequestStream.current_packet_frame_parses (context.client.take count) context.client[count]
    bytes source.bytes state.framer old delivered joined
    (by simpa only [List.length_take_of_le (Nat.le_of_lt present)] using oldCount) frame.bytes (Array.mem_of_getElem? frame.selected)
  refine ⟨count, present, selected.1, selected.2,
    ⟨next, after, source.nextFramer.trans empty, ?_, .consumed received history executed continued,
      .initial, previousPackets ++ packets, by simp only [List.length_append, previousCount, packetCount], ?_⟩,
    rfl, rfl, .initial⟩
  · rw [receivedAfter, input, consumed]
    simp only [SessionRequestStream.wire, Channel.bytes_toList]
  · rw [emitted, previousOutput, List.flatMap_append]

end Process.SessionCompletedAnchor
