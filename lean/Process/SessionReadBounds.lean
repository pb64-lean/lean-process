module

public import Process.SessionClientCuts
public import Process.SessionStreamLaws
public import Process.SessionRequestStream
public import Process.SessionServerOutput
public import Process.SessionServerJournal
import all Process.SessionEpochJournal
import all Process.SessionStreamLaws
import all Process.SessionRequestStream
import all Process.SessionClientCuts
import all Process.SessionServerOutput
import all ProcessGuard.Protocol

public section

namespace Process.SessionReadBounds

open ProcessGuard Process.SessionClientHistory Process.SessionStreamLaws
open Process.Effect ProcessGuard.Posix

def responseWord (packet : SessionServerOutput.Packet) : Word ValidResponse :=
  SessionStreamLaws.responseWord packet.response packet.encoding

theorem response_bytes (packets : List SessionServerOutput.Packet) :
    bytes (packets.map responseWord) = packets.flatMap SessionServerOutput.Packet.bytes := by
  simp only [bytes, List.flatMap_map, responseWord, SessionStreamLaws.responseWord]
  congr 1
  funext packet
  exact congrArg ByteArray.toList packet.encoding.property.1

theorem client_response_bytes (packets : List Packet) :
    bytes (packets.map packetResponse) = replyBytes packets := by
  simp only [bytes, List.flatMap_map, packetResponse, replyBytes]

/-- At a server read boundary, complete client replies are bounded by the
responses already emitted by completed source frame handlers. -/
theorem response_count (client : List Packet) (server : List SessionServerOutput.Packet)
    (ordered : (replyBytes client).IsPrefix (server.flatMap SessionServerOutput.Packet.bytes)) :
    client.length ≤ server.length := by
  have counted := responseCode.count_le (client.map packetResponse) (server.map responseWord)
    (by simpa only [client_response_bytes, response_bytes] using ordered)
  simpa only [List.length_map] using counted

private theorem byte_prefix (first : ByteArray) (packets : List Packet)
    (ordered : first.toList.IsPrefix (requestBytes packets)) :
    ∃ rest : ByteArray, first ++ rest = SessionRequestStream.wire packets := by
  obtain ⟨rest, joined⟩ := ordered
  refine ⟨⟨rest.toArray⟩, ?_⟩
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa only [ByteArray.data_append, Array.toList_append, List.toList_toArray,
    SessionRequestStream.wire, Channel.bytes_toList] using joined

/-- The native FIFO and a chronological client cut bound each actual server
read to one new frame, regardless of read fragmentation. -/
theorem read_at_most_one (client : List Packet) (server : List SessionServerOutput.Packet)
    (completed : Nat) (bounded : completed ≤ client.length)
    (consumed chunk : ByteArray) (state : Framer) (old : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed state old)
    (serverFrames : server.map SessionServerOutput.Packet.frame = old.toList)
    (input : (consumed ++ chunk).toList.IsPrefix (requestBytes (client.take (completed + 1))))
    (output : (replyBytes (client.take completed)).IsPrefix (server.flatMap SessionServerOutput.Packet.bytes)) :
    (state.feed chunk).error = none ∧ (state.feed chunk).frames.size ≤ 1 ∧
      completed ≤ old.size ∧ (old ++ (state.feed chunk).frames).size ≤ completed + 1 := by
  obtain ⟨rest, split⟩ := byte_prefix (consumed ++ chunk) (client.take (completed + 1)) input
  have complete := SessionRequestStream.feed_wire (client.take (completed + 1))
  have valid : (Framer.empty.feed (consumed ++ chunk)).error = none :=
    Framer.feed_prefix_valid _ _ rest (by rw [split, complete])
  have previous := Framer.delivered_exact delivered
  rw [Framer.feed_append _ _ _ (by rw [previous]), previous] at valid
  have all := Framer.Delivered.chunk consumed state old chunk delivered valid
  have framed := (SessionRequestStream.consumed_prefix_frames (client.take (completed + 1))
    (consumed ++ chunk) rest split _ _ all).2
  have limit : (old ++ (state.feed chunk).frames).size ≤ completed + 1 :=
    Nat.le_trans framed (by simp only [List.length_take]; omega)
  have replies := response_count (client.take completed) server output
  have count : server.length = old.size := by
    simpa only [List.length_map, Array.length_toList] using congrArg List.length serverFrames
  have lower : completed ≤ old.size := by
    rw [List.length_take_of_le bounded, count] at replies
    exact replies
  exact ⟨valid, SessionRequestStream.at_most_one_new_frame old _ completed limit lower, lower, limit⟩

theorem source_read_at_most_one (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent received : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io sent)
    (reads : ControlObservation.ReadJournalBoundary io received) (descriptor : Fd)
    (outputNative : SessionServerOutput.SilentNative io (sent descriptor))
    (inputNative : ControlObservation.Native io (received descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after →
      sent descriptor after = sent descriptor before ∧ received descriptor after = received descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started before readAt : world)
    (empty : initial.framer = Framer.empty) (sentEmpty : sent descriptor started = []) (receivedEmpty : received descriptor started = [])
    (history : ChannelEpoch.InputHistory io descriptor quiet initial started state before)
    (chunk : ByteArray) (maximum : UInt32) (read : io.execute (Posix.read descriptor maximum) before (.ok chunk) readAt)
    (clientSent clientReceived : Nat → List UInt8) (position : world → Nat)
    (sentMonotone : ∀ first last, first ≤ last → (clientSent first).IsPrefix (clientSent last))
    (receivedMonotone : ∀ first last, first ≤ last → (clientReceived first).IsPrefix (clientReceived last))
    (clientFirst clientLast : Nat) (clientPackets : List Packet)
    (client : SessionClientCuts.Packets clientSent clientReceived clientFirst clientPackets clientLast)
    (clientSentEmpty : clientSent clientFirst = []) (clientReceivedEmpty : clientReceived clientFirst = [])
    (ordered : position readAt ≤ clientLast)
    (inputFifo : (received descriptor readAt).IsPrefix (clientSent (position readAt)))
    (outputFifo : (clientReceived (position readAt)).IsPrefix (sent descriptor readAt)) :
    ∃ (bytes : ByteArray) (old : Array ByteArray) (packets : List SessionServerOutput.Packet) (completed : Nat),
      Framer.Delivered Framer.empty bytes state.framer old ∧ packets.map SessionServerOutput.Packet.frame = old.toList ∧
      SessionServerOutput.InputPacketHistory io descriptor quiet initial started packets state before ∧
      sent descriptor readAt = packets.flatMap SessionServerOutput.Packet.bytes ∧
      received descriptor readAt = (bytes ++ chunk).toList ∧ completed ≤ clientPackets.length ∧
      (replyBytes (clientPackets.take completed)).IsPrefix (packets.flatMap SessionServerOutput.Packet.bytes) ∧
      (bytes ++ chunk).toList.IsPrefix (requestBytes (clientPackets.take (completed + 1))) ∧
      (state.framer.feed chunk).error = none ∧ (state.framer.feed chunk).frames.size ≤ 1 ∧
      completed ≤ old.size ∧ (old ++ (state.framer.feed chunk).frames).size ≤ completed + 1 := by
  obtain ⟨bytes, old, packets, delivered, supplied, source, output, input⟩ :=
    SessionServerOutput.input_history_journals io runtime sent received writes reads descriptor outputNative inputNative
      quiet silent initial state started before history
  rw [empty] at delivered
  have emitted : sent descriptor readAt = packets.flatMap SessionServerOutput.Packet.bytes := by
    rw [outputNative.read read, output, sentEmpty, List.nil_append]
  have consumed : received descriptor readAt = (bytes ++ chunk).toList := by
    rw [reads.native read, input, receivedEmpty, List.nil_append]
    simp only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append]
  obtain ⟨completed, bounded, replies, requests⟩ := client.fresh_cut clientSent clientReceived sentMonotone receivedMonotone
    clientFirst clientLast (position readAt) clientPackets clientSentEmpty clientReceivedEmpty ordered
  have replyBound : (replyBytes (clientPackets.take completed)).IsPrefix (packets.flatMap SessionServerOutput.Packet.bytes) := by
    rw [← emitted]
    exact replies.trans outputFifo
  have requestBound : (bytes ++ chunk).toList.IsPrefix (requestBytes (clientPackets.take (completed + 1))) := by
    rw [← consumed]
    exact inputFifo.trans requests
  obtain ⟨valid, one, lower, upper⟩ := read_at_most_one clientPackets packets completed bounded bytes chunk state.framer old
    delivered supplied requestBound replyBound
  exact ⟨bytes, old, packets, completed, delivered, supplied, source, emitted, consumed, bounded, replyBound, requestBound,
    valid, one, lower, upper⟩

/-- A read that delivers a request consumes exactly the corresponding complete
request prefix and starts the next framing interval empty. -/
theorem request_read_exhausts (client : List Packet) (server : List SessionServerOutput.Packet)
    (completed : Nat) (bounded : completed ≤ client.length)
    (consumed chunk : ByteArray) (state : Framer) (old : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed state old)
    (serverFrames : server.map SessionServerOutput.Packet.frame = old.toList)
    (input : (consumed ++ chunk).toList.IsPrefix (requestBytes (client.take (completed + 1))))
    (output : (replyBytes (client.take completed)).IsPrefix (server.flatMap SessionServerOutput.Packet.bytes))
    (newFrame : (state.feed chunk).frames.size ≠ 0) :
    completed < client.length ∧ old.size = completed ∧ (state.feed chunk).frames.size = 1 ∧
      consumed ++ chunk = SessionRequestStream.wire (client.take (completed + 1)) ∧
      (state.feed chunk).framer = Framer.empty ∧
      server.flatMap SessionServerOutput.Packet.bytes = replyBytes (client.take completed) := by
  obtain ⟨valid, one, lower, upper⟩ := read_at_most_one client server completed bounded consumed chunk state old
    delivered serverFrames input output
  have currentCount : (state.feed chunk).frames.size = 1 := by omega
  have previousCount : old.size = completed := by rw [Array.size_append, currentCount] at upper; omega
  obtain ⟨rest, split⟩ := byte_prefix (consumed ++ chunk) (client.take (completed + 1)) input
  have all := Framer.Delivered.chunk consumed state old chunk delivered valid
  have framed := (SessionRequestStream.consumed_prefix_frames (client.take (completed + 1))
    (consumed ++ chunk) rest split _ _ all).2
  have enough : completed < client.length := by
    rw [Array.size_append, previousCount, currentCount, List.length_take] at framed
    omega
  have exactCount : (old ++ (state.feed chunk).frames).size = (client.take (completed + 1)).length := by
    rw [Array.size_append, previousCount, currentCount, List.length_take_of_le (by omega)]
  obtain ⟨exhausted, empty, _⟩ := SessionRequestStream.consumed_all_frames (client.take (completed + 1))
    (consumed ++ chunk) rest split _ _ all exactCount
  have serverCount : server.length = completed := by
    have same := congrArg List.length serverFrames
    simpa only [List.length_map, Array.length_toList, previousCount] using same
  have wordPrefix := responseCode.words_prefix ((client.take completed).map packetResponse) (server.map responseWord)
    (by simpa only [client_response_bytes, response_bytes] using output)
  have wordEq := wordPrefix.eq_of_length_le (by simp only [List.length_map, serverCount, List.length_take_of_le bounded]; exact Nat.le_refl _)
  have bytesEq := congrArg bytes wordEq
  exact ⟨enough, previousCount, currentCount, exhausted, empty,
    by simpa only [client_response_bytes, response_bytes] using bytesEq.symm⟩

end Process.SessionReadBounds
