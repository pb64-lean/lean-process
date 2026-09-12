module

public import Process.SessionEpochJournal
import all ProcessGuard.Protocol

public section

namespace Process.SessionStreamLaws

open ProcessGuard Process.Guard.Client

/-- Complete protocol messages form a nonempty prefix-free byte code. -/
structure Code (valid : List UInt8 → Prop) : Prop where
  nonempty : ∀ bytes, valid bytes → bytes ≠ []
  prefix_equal : ∀ first second, valid first → valid second → first.IsPrefix second → first = second

abbrev Word (valid : List UInt8 → Prop) := {bytes : List UInt8 // valid bytes}

def bytes (words : List (Word valid)) : List UInt8 := words.flatMap Subtype.val

theorem Code.words_prefix (code : Code valid) (first second : List (Word valid))
    (ordered : (bytes first).IsPrefix (bytes second)) : first.IsPrefix second := by
  induction first generalizing second with
  | nil => exact List.nil_prefix
  | cons head tail ih =>
    cases second with
    | nil =>
      have empty := List.eq_nil_of_prefix_nil ordered
      have headEmpty : head.val = [] := (List.append_eq_nil_iff.mp empty).1
      exact False.elim (code.nonempty head.val head.property headEmpty)
    | cons next rest =>
      have left : head.val.IsPrefix (bytes (next :: rest)) :=
        (List.prefix_append head.val (bytes tail)).trans ordered
      have right : next.val.IsPrefix (bytes (next :: rest)) := List.prefix_append _ _
      have sameBytes : head.val = next.val := by
        rcases List.prefix_or_prefix_of_prefix left right with forward | backward
        · exact code.prefix_equal head.val next.val head.property next.property forward
        · exact (code.prefix_equal next.val head.val next.property head.property backward).symm
      have same : head = next := Subtype.ext sameBytes
      subst next
      have remaining : (bytes tail).IsPrefix (bytes rest) :=
        (List.prefix_append_right_inj head.val).mp ordered
      obtain ⟨suffix, exact⟩ := ih rest remaining
      exact ⟨suffix, by simpa only [List.cons_append] using congrArg (head :: ·) exact⟩

theorem Code.count_le (code : Code valid) (first second : List (Word valid))
    (ordered : (bytes first).IsPrefix (bytes second)) : first.length ≤ second.length :=
  (code.words_prefix first second ordered).length_le

/-- A reader completing as many messages as a checked producer prefix must
have consumed its final message completely. -/
theorem Code.last_word_exhausted (code : Code valid)
    (consumed completed : List (Word valid)) (last : Word valid)
    (emitted remaining : List UInt8) (split : emitted ++ remaining = last.val)
    (ordered : (bytes consumed).IsPrefix (bytes completed ++ emitted))
    (count : consumed.length = completed.length + 1) :
    consumed = completed ++ [last] ∧ remaining = [] ∧ bytes consumed = bytes completed ++ emitted := by
  have producerPrefix : (bytes completed ++ emitted).IsPrefix (bytes (completed ++ [last])) := by
    refine ⟨remaining, ?_⟩
    simp only [bytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc, split]
  have aligned := code.words_prefix consumed (completed ++ [last]) (ordered.trans producerPrefix)
  have same : consumed = completed ++ [last] := aligned.eq_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
  rw [same] at ordered
  have bytePrefix : last.val.IsPrefix emitted := by
    simpa only [bytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.prefix_append_right_inj] using ordered
  have whole : emitted = last.val := (show emitted.IsPrefix last.val from ⟨remaining, split⟩).eq_of_length_le bytePrefix.length_le
  have empty : remaining = [] := by
    have lengths := congrArg List.length split
    simp only [List.length_append, whole] at lengths
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨same, empty, by simp only [same, bytes, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, whole]⟩

def ValidResponse (wire : List UInt8) : Prop := ∃ reply, ResponseAccumulator.empty.parse wire = .ok reply

theorem responseCode : Code ValidResponse where
  nonempty bytes valid := by
    rintro rfl
    obtain ⟨reply, parsed⟩ := valid
    cases parsed
  prefix_equal first second firstValid secondValid ordered := by
    obtain ⟨reply, parsed⟩ := firstValid
    obtain ⟨other, decoded⟩ := secondValid
    obtain ⟨suffix, exact⟩ := ordered
    rw [← exact] at decoded
    obtain ⟨empty, same⟩ := ResponseAccumulator.parse_success_prefix _ _ _ _ _ parsed decoded
    simpa only [empty, List.append_nil] using exact

def responseWord (response : Response) (encoding : Response.Encoding response) : Word ValidResponse :=
  ⟨encoding.val.toList, response.reply, encoding.property.2⟩

def packetResponse (packet : SessionClientHistory.Packet) : Word ValidResponse :=
  ⟨packet.bytes, packet.reply, packet.parsed⟩

def ValidRequest (wire : List UInt8) : Prop :=
  ∃ request, Nonempty (Request.Encoding request) ∧ wire = request.encode.toList

private theorem request_prefix_equal (first second : Request)
    (firstEncoding : Request.Encoding first) (secondEncoding : Request.Encoding second)
    (ordered : first.encode.toList.IsPrefix second.encode.toList) : first.encode.toList = second.encode.toList := by
  obtain ⟨suffix, exact⟩ := ordered
  let tail : ByteArray := ⟨suffix.toArray⟩
  have encoded : first.encode ++ tail = second.encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append, tail,
      List.toList_toArray] using exact
  have delivered : Framer.Delivered Framer.empty first.encode
      (Framer.empty.feed first.encode).framer (Framer.empty.feed first.encode).frames := by
    simpa using (Framer.Delivered.chunk ByteArray.empty Framer.empty #[] first.encode .empty firstEncoding.framing)
  have member : firstEncoding.frame ∈ (Framer.empty.feed first.encode).frames := by
    rw [firstEncoding.frames]
    simp
  have exhausted := Channel.request_frame_exhausts_encoding second secondEncoding first.encode tail encoded _ _ delivered
    firstEncoding.frame member
  have tailEmpty : suffix = [] := by
    have size : tail.size = 0 := by simpa [ByteArray.isEmpty] using exhausted.1
    change suffix.toArray.size = 0 at size
    exact List.eq_nil_of_length_eq_zero (by simpa only [List.size_toArray] using size)
  simpa only [tailEmpty, List.append_nil] using exact

theorem requestCode : Code ValidRequest where
  nonempty wire valid := by
    obtain ⟨request, ⟨encoding⟩, rfl⟩ := valid
    intro empty
    have encodedEmpty : request.encode = ByteArray.empty := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      change request.encode.data.toList = []
      simpa only [Channel.bytes_toList] using empty
    have frames := encoding.frames
    rw [encodedEmpty] at frames
    have sizes := congrArg Array.size frames
    simp [Framer.feed, Framer.feedBytes] at sizes
  prefix_equal first second firstValid secondValid ordered := by
    obtain ⟨left, ⟨leftEncoding⟩, rfl⟩ := firstValid
    obtain ⟨right, ⟨rightEncoding⟩, rfl⟩ := secondValid
    exact request_prefix_equal left right leftEncoding rightEncoding ordered

def requestWord (request : Request) (encoding : Request.Encoding request) : Word ValidRequest :=
  ⟨request.encode.toList, request, ⟨encoding⟩, rfl⟩

end Process.SessionStreamLaws
