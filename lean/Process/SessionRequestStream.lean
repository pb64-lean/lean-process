module

public import Process.SessionEpochJournal
import all Process.SessionEpochJournal
import all ProcessGuard.Protocol
import all Process.Channel

public section

namespace Process.SessionRequestStream

open ProcessGuard Process.SessionClientHistory

def wire (packets : List Packet) : ByteArray := ⟨(requestBytes packets).toArray⟩

def frames (packets : List Packet) : List ByteArray := packets.map (fun packet => packet.encoding.frame)

theorem wire_cons (packet : Packet) (packets : List Packet) :
    wire (packet :: packets) = packet.request.encode ++ wire packets := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [wire, requestBytes, List.flatMap_cons, ByteArray.data_append, Array.toList_append,
    List.toList_toArray, Channel.bytes_toList]

theorem packet_feed_exact (packet : Packet) :
    Framer.empty.feed packet.request.encode = ⟨Framer.empty, #[packet.encoding.frame], none⟩ := by
  have empty := Framer.eq_empty_of_pending_empty _ packet.encoding.pending
  have sameFrames := packet.encoding.frames
  have valid := packet.encoding.framing
  cases fed : Framer.empty.feed packet.request.encode
  simp only [fed] at empty sameFrames valid
  cases empty
  cases sameFrames
  cases valid
  rfl

theorem feed_wire (packets : List Packet) :
    Framer.empty.feed (wire packets) = ⟨Framer.empty, (frames packets).toArray, none⟩ := by
  induction packets with
  | nil => rfl
  | cons packet packets ih =>
    rw [wire_cons, Framer.feed_append _ _ _ packet.encoding.framing, packet_feed_exact]
    dsimp only
    rw [ih]
    congr 1
    apply Array.toList_inj.mp
    simp [frames]

theorem consumed_prefix_frames (packets : List Packet) (consumed suffix : ByteArray)
    (split : consumed ++ suffix = wire packets) (framer : Framer) (completed : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed framer completed) :
    completed.toList.IsPrefix (frames packets) ∧ completed.size ≤ packets.length := by
  have batch := Framer.delivered_exact delivered
  have valid : (Framer.empty.feed consumed).error = none := by rw [batch]
  have allFrames := congrArg Framer.FeedResult.frames (feed_wire packets)
  rw [← split, Framer.feed_append _ _ _ valid, batch] at allFrames
  change completed ++ (framer.feed suffix).frames = (frames packets).toArray at allFrames
  have ordered : completed.toList.IsPrefix (frames packets) := by
    refine ⟨(framer.feed suffix).frames.toList, ?_⟩
    simpa only [Array.toList_append, List.toList_toArray] using congrArg Array.toList allFrames
  refine ⟨ordered, ?_⟩
  simpa only [Array.length_toList, frames, List.length_map] using ordered.length_le

theorem at_most_one_new_frame (old chunk : Array ByteArray) (completedReplies : Nat)
    (bounded : (old ++ chunk).size ≤ completedReplies + 1)
    (responses : completedReplies ≤ old.size) : chunk.size ≤ 1 := by
  rw [Array.size_append] at bounded
  omega

theorem consumed_all_frames (packets : List Packet) (consumed suffix : ByteArray)
    (split : consumed ++ suffix = wire packets) (framer : Framer) (completed : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed framer completed)
    (count : completed.size = packets.length) :
    consumed = wire packets ∧ framer = Framer.empty ∧ suffix = ByteArray.empty := by
  have batch := Framer.delivered_exact delivered
  have valid : (Framer.empty.feed consumed).error = none := by rw [batch]
  have full := feed_wire packets
  rw [← split, Framer.feed_append _ _ _ valid, batch] at full
  have allFrames := congrArg Framer.FeedResult.frames full
  change completed ++ (framer.feed suffix).frames = (frames packets).toArray at allFrames
  have sizes := congrArg Array.size allFrames
  simp only [Array.size_append, List.size_toArray, frames, List.length_map, count] at sizes
  have noFrames : (framer.feed suffix).frames = #[] := Array.size_eq_zero_iff.mp (by omega)
  have error := congrArg Framer.FeedResult.error full
  have pending := congrArg (fun result : Framer.FeedResult => result.framer.pending.isEmpty) full
  obtain ⟨noBytes, emptyPending⟩ := Framer.feed_empty_output framer suffix error noFrames pending
  have noSuffix : suffix = ByteArray.empty := by
    apply ByteArray.ext
    apply Array.size_eq_zero_iff.mp
    have noSize : suffix.size = 0 := by simpa only [ByteArray.isEmpty, beq_iff_eq] using noBytes
    exact noSize
  refine ⟨?_, Framer.eq_empty_of_pending_empty framer emptyPending, noSuffix⟩
  simpa only [noSuffix, ByteArray.append_empty] using split

theorem current_packet_frames (prior : List Packet) (current : Packet)
    (consumed chunk : ByteArray) (state : Framer) (old : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed state old)
    (split : consumed ++ chunk = wire (prior ++ [current]))
    (count : old.size = prior.length) :
    (state.feed chunk).frames = #[current.encoding.frame] := by
  have batch := Framer.delivered_exact delivered
  have valid : (Framer.empty.feed consumed).error = none := by rw [batch]
  have full := feed_wire (prior ++ [current])
  rw [← split, Framer.feed_append _ _ _ valid, batch] at full
  have allFrames := congrArg Framer.FeedResult.frames full
  change old ++ (state.feed chunk).frames = (frames (prior ++ [current])).toArray at allFrames
  have remaining := congrArg (fun values : Array ByteArray => values.toList.drop prior.length) allFrames
  have noOld : old.toList.drop prior.length = [] := by
    exact List.drop_eq_nil_of_le (by simpa only [Array.length_toList, count] using Nat.le_refl prior.length)
  have noPrior : (frames prior).drop prior.length = [] := by
    have length : (frames prior).length = prior.length := by simp [frames]
    rw [← length, List.drop_length]
  simp only [frames] at noPrior
  simp only [Array.toList_append, frames, List.map_append, List.map_cons,
    List.map_nil, List.drop_append, Array.length_toList, count,
    List.length_map, Nat.sub_self, List.drop_zero] at remaining
  rw [noOld, noPrior] at remaining
  exact Array.toList_inj.mp remaining

theorem current_packet_frame_parses (prior : List Packet) (current : Packet)
    (consumed chunk : ByteArray) (state : Framer) (old : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed state old)
    (split : consumed ++ chunk = wire (prior ++ [current]))
    (count : old.size = prior.length) (selected : ByteArray)
    (member : selected ∈ (state.feed chunk).frames) :
    selected = current.encoding.frame ∧ parseRequestBytes selected = .ok current.request := by
  rw [current_packet_frames prior current consumed chunk state old delivered split count] at member
  have same : selected = current.encoding.frame := by simpa using member
  exact ⟨same, same ▸ current.encoding.parsed⟩

end Process.SessionRequestStream
