module

public import Process.Channel
import all ProcessGuard.Replies

public section

namespace Process.Guard.Client.ResponseAccumulator

theorem pending_size (accumulator next : ResponseAccumulator) (byte : UInt8)
    (fed : accumulator.feedByte byte = .pending next) : next.size = accumulator.size + 1 := by
  unfold feedByte at fed
  split at fed
  · cases fed
  · split at fed
    · split at fed <;> cases fed
    · split at fed
      · rename_i stored accepted
        cases fed
        exact successful_push_increases_size accumulator next byte accepted
      · cases fed

theorem parsed_size (accumulator : ResponseAccumulator) (bytes : List UInt8) (reply : Reply)
    (parsed : accumulator.parse bytes = .ok reply) :
    accumulator.size + bytes.length ≤ maxResponseBytes + 1 := by
  induction bytes generalizing accumulator with
  | nil => cases parsed
  | cons byte bytes ih =>
    simp only [parse] at parsed
    cases fed : accumulator.feedByte byte with
    | pending next =>
      simp only [fed] at parsed
      have bounded := ih next parsed
      have size := pending_size accumulator next byte fed
      simp only [List.length_cons]
      omega
    | failed error => simp only [fed] at parsed; cases parsed
    | complete actual =>
      simp only [fed] at parsed
      cases bytes with
      | nil =>
        have bounded := accumulator.size_le_max
        simp only [List.length_singleton]
        omega
      | cons head tail => simp at parsed

end Process.Guard.Client.ResponseAccumulator

namespace ProcessGuard.Response

theorem Encoding.size_le_max (response : Response) (encoding : Encoding response) :
    encoding.val.size ≤ Process.Guard.Client.maxResponseBytes + 1 := by
  have bounded := Process.Guard.Client.ResponseAccumulator.parsed_size .empty encoding.val.toList response.reply encoding.property.2
  have emptySize : Process.Guard.Client.ResponseAccumulator.empty.size = 0 := rfl
  rw [emptySize, Nat.zero_add] at bounded
  simpa only [Process.Channel.bytes_toList, Array.length_toList, ByteArray.size] using bounded

theorem Encoding.size_le_usize (response : Response) (encoding : Encoding response) :
    encoding.val.size ≤ USize.size := by
  have bounded := encoding.size_le_max response
  have platform := USize.le_size
  simp only [Process.Guard.Client.maxResponseBytes] at bounded
  omega

end ProcessGuard.Response

namespace ProcessGuard.SendEffects

open Process.Effect Posix

theorem write_buffer_bounded (descriptor actual : Fd) (response : Response) (bytes : ByteArray)
    (trace : List (Event Operation))
    (invoked : Invokes (program descriptor response) trace (.write actual bytes)) :
    bytes.size ≤ USize.size := by
  unfold program at invoked
  split at invoked
  · cases invoked
  · rename_i encoding _
    cases invoked with
    | here => exact encoding.size_le_usize response
    | step remaining => cases remaining

theorem written_buffer_bounded (descriptor : Fd) (response : Response) (bytes : ByteArray)
    (trace : List (Event Operation))
    (invoked : InvokesWhere (Operation.Writes descriptor bytes) (program descriptor response) trace) :
    bytes.size ≤ USize.size := by
  obtain ⟨encoding, rfl, _⟩ := write_has_encoding descriptor response bytes trace invoked
  exact encoding.size_le_usize response

end ProcessGuard.SendEffects
