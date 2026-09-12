module

public import Process.Guard.Client
public import Process.Ownership
import all ProcessGuard.Posix
import all Process.Guard.Client
import all ProcessGuard.Replies

public section

/-! Byte conservation and response causality for an exclusively owned socket epoch. -/

namespace Process.Channel

open ProcessGuard ProcessGuard.Posix Process.Effect Process.Guard.Client
open Process.Guard.Client.Client

private theorem bytes_toList_loop (bytes : ByteArray) (offset : Nat) (reversed : List UInt8) :
    ByteArray.toList.loop bytes offset reversed = reversed.reverse ++ bytes.data.toList.drop offset := by
  rw [ByteArray.toList.loop]
  split
  · rename_i bound
    rw [bytes_toList_loop bytes (offset + 1) (bytes.get! offset :: reversed),
      List.reverse_cons, List.append_assoc]
    have listBound : offset < bytes.data.toList.length := bound
    rw [List.drop_eq_getElem_cons listBound]
    simp [ByteArray.get!, bound]
    rfl
  · rename_i finished
    have listBound : bytes.data.toList.length ≤ offset := by simpa using Nat.le_of_not_lt finished
    rw [List.drop_eq_nil_of_le listBound, List.append_nil]
termination_by bytes.size - offset

theorem bytes_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  exact (bytes_toList_loop bytes 0 []).trans (by simp)

/-- Successful native writes append exactly their returned slice; EINTR appends nothing. -/
def WriteNativeStep : {α : Type} → List UInt8 → WriteEffects.Operation α → α → List UInt8 → Prop
  | _, before, .write _ bytes offset count, result, after =>
      match result with
      | .error _ => after = before
      | .ok written => written.toNat ≤ count ∧
          after = before ++ (bytes.toList.drop offset).take written.toNat

theorem writes_refine_bytes (descriptor : Fd) (bytes : ByteArray)
    (offset : Nat) (trace : List (Event WriteEffects.Operation))
    (written : WriteEffects.Writes descriptor bytes offset trace bytes.size)
    (before after : List UInt8)
    (observed : Observes WriteNativeStep before trace after) :
    after = before ++ bytes.toList.drop offset := by
  generalize finishEq : bytes.size = finish at written
  induction written generalizing before after with
  | empty offset =>
      cases observed
      subst offset
      rw [bytes_toList]
      have length : bytes.size = bytes.data.toList.length := rfl
      rw [length, List.drop_length, List.append_nil]
  | interrupted offset trace finish unfinished written ih =>
      cases observed with
      | cons interrupted rest =>
          change _ = before at interrupted
          subst interrupted
          exact ih _ _ rest finishEq
  | written offset count trace finish unfinished positive bounded written ih =>
      cases observed with
      | cons output rest =>
          obtain ⟨_, output⟩ := output
          rw [ih _ _ rest finishEq, output, List.append_assoc, ← List.drop_drop,
            List.take_append_drop]

structure WriteBoundary (semantics : MonadSemantics IO (List UInt8)) : Prop where
  native : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
    semantics.execute (WriteEffects.invoke operation) before result after →
      WriteNativeStep before operation result after

theorem writes_prefix_bytes (descriptor : Fd) (bytes : ByteArray)
    (offset finish : Nat) (trace : List (Event WriteEffects.Operation))
    (written : WriteEffects.Writes descriptor bytes offset trace finish)
    (before after : List UInt8) (observed : Observes WriteNativeStep before trace after) :
    after ++ bytes.toList.drop finish = before ++ bytes.toList.drop offset := by
  induction written generalizing before after with
  | empty offset => cases observed; rfl
  | interrupted offset trace finish unfinished written ih =>
    cases observed with
    | cons interrupted rest =>
      change _ = before at interrupted
      subst interrupted
      exact ih _ _ rest
  | written offset count trace finish unfinished positive bounded written ih =>
    cases observed with
    | cons output rest =>
      obtain ⟨_, output⟩ := output
      rw [ih _ _ rest, output, List.append_assoc, ← List.drop_drop, List.take_append_drop]

private theorem write_step_invocation (descriptor actual : Fd) (bytes payload : ByteArray)
    (initial offset count : Nat) (trace : List (Event WriteEffects.Operation))
    (invoked : Invokes (WriteEffects.step descriptor bytes initial) trace
      (.write actual payload offset count)) :
    trace = [] ∧ actual = descriptor ∧ payload = bytes ∧ offset = initial ∧
      count = bytes.size - initial ∧ initial < bytes.size := by
  unfold WriteEffects.step at invoked
  split at invoked
  · cases invoked
  · rename_i unfinished
    cases invoked with
    | here => exact ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩
    | step remaining =>
      dsimp only at remaining
      split at remaining
      · split at remaining <;> cases remaining
      · split at remaining
        · cases remaining
        · split at remaining <;> cases remaining

/-- Every write-loop prefix consists only of earlier, non-overlapping payload slices. -/
theorem write_invocation_prefix (descriptor actual : Fd) (bytes payload : ByteArray)
    (initial offset count : Nat) (trace : List (Event WriteEffects.Operation))
    (invoked : (WriteEffects.machine descriptor bytes).Invokes initial trace
      (.write actual payload offset count)) :
    actual = descriptor ∧ payload = bytes ∧ count = bytes.size - offset ∧ offset < bytes.size ∧
      WriteEffects.Writes descriptor bytes initial trace offset := by
  generalize operationEq : WriteEffects.Operation.write actual payload offset count = operation at invoked
  induction invoked with
  | here invoked =>
    rw [← operationEq] at invoked
    obtain ⟨rfl, rfl, rfl, rfl, rfl, unfinished⟩ :=
      write_step_invocation descriptor actual bytes payload _ offset count _ invoked
    exact ⟨rfl, rfl, rfl, unfinished, .empty _⟩
  | next execution remaining ih =>
    obtain ⟨unfinished, alternatives⟩ := WriteEffects.step_continues _ _ _ _ _ execution
    obtain ⟨sameDescriptor, sameBytes, sameCount, within, earlier⟩ := ih operationEq
    refine ⟨sameDescriptor, sameBytes, sameCount, within, ?_⟩
    rcases alternatives with ⟨rfl, rfl⟩ | ⟨written, positive, bounded, rfl, rfl⟩
    · exact .interrupted _ _ _ unfinished earlier
    · exact .written _ _ _ _ unfinished positive bounded earlier

theorem write_prefix_has_checked_payload (descriptor actual : Fd) (bytes payload : ByteArray)
    (offset count : Nat) (trace : List (Event WriteEffects.Operation))
    (invoked : (WriteEffects.machine descriptor bytes).Invokes 0 trace (.write actual payload offset count))
    (before after : List UInt8) (observed : Observes WriteNativeStep before trace after) :
    actual = descriptor ∧ payload = bytes ∧
      after ++ bytes.toList.drop offset = before ++ bytes.toList := by
  obtain ⟨sameDescriptor, sameBytes, _, _, written⟩ :=
    write_invocation_prefix descriptor actual bytes payload 0 offset count trace invoked
  exact ⟨sameDescriptor, sameBytes, by
    simpa only [List.drop_zero] using writes_prefix_bytes descriptor bytes 0 offset trace written before after observed⟩

def WriteJournalStep (journal : Fd → world → List UInt8) :
    {α : Type} → world → WriteEffects.Operation α → α → world → Prop
  | _, before, .write descriptor bytes offset count, result, after =>
      WriteNativeStep (journal descriptor before) (.write descriptor bytes offset count) result
        (journal descriptor after)

structure WriteJournalBoundary (semantics : MonadSemantics IO world)
    (journal : Fd → world → List UInt8) : Prop where
  native : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
    semantics.execute (WriteEffects.invoke operation) before result after →
      WriteJournalStep journal before operation result after

theorem writes_prefix_journal (journal : Fd → world → List UInt8)
    (descriptor : Fd) (bytes : ByteArray) (offset finish : Nat)
    (trace : List (Event WriteEffects.Operation))
    (written : WriteEffects.Writes descriptor bytes offset trace finish)
    (before after : world) (observed : Observes (WriteJournalStep journal) before trace after) :
    journal descriptor after ++ bytes.toList.drop finish =
      journal descriptor before ++ bytes.toList.drop offset := by
  induction written generalizing before after with
  | empty offset => cases observed; rfl
  | interrupted offset trace finish unfinished written ih =>
    cases observed with
    | cons interrupted rest =>
      change journal descriptor _ = journal descriptor before at interrupted
      rw [ih _ _ rest, interrupted]
  | written offset count trace finish unfinished positive bounded written ih =>
    cases observed with
    | cons output rest =>
      obtain ⟨_, output⟩ := output
      rw [ih _ _ rest, output, List.append_assoc, ← List.drop_drop, List.take_append_drop]

/-- Bytes emitted by an active checked response writer remain a prefix of that response. -/
theorem send_prefix_journal (journal : Fd → world → List UInt8)
    (descriptor : Fd) (response : Response) (bytes : ByteArray)
    (sendTrace : List (Event SendEffects.Operation))
    (sending : InvokesWhere (SendEffects.Operation.Writes descriptor bytes)
      (SendEffects.program descriptor response) sendTrace)
    (trace : List (Event WriteEffects.Operation)) (offset : Nat)
    (written : WriteEffects.Writes descriptor bytes 0 trace offset)
    (before after : world) (observed : Observes (WriteJournalStep journal) before trace after) :
    ∃ encoding : Response.Encoding response,
      bytes = encoding.val ∧ journal descriptor after ++ encoding.val.toList.drop offset =
        journal descriptor before ++ encoding.val.toList := by
  obtain ⟨encoding, sameBytes, _⟩ := SendEffects.write_has_encoding descriptor response bytes sendTrace sending
  refine ⟨encoding, sameBytes, ?_⟩
  rw [← sameBytes]
  simpa only [List.drop_zero] using writes_prefix_journal journal descriptor bytes 0 offset trace written before after observed

/-- The production write loop appends exactly one payload, including all short-write retries. -/
theorem writeAll_io_refines_bytes (semantics : MonadSemantics IO (List UInt8))
    (runtime : Machine.LoopBoundary semantics) (boundary : WriteBoundary semantics)
    (descriptor : Fd) (bytes : ByteArray) (before after : List UInt8)
    (execution : semantics.execute (writeAll descriptor bytes) before (.ok ()) after) :
    after = before ++ bytes.toList := by
  unfold writeAll at execution
  split at execution
  · cases (semantics.pure_inv execution).1
  · obtain ⟨middle, checked, written, returned⟩ := semantics.bind_inv execution
    obtain ⟨value, state⟩ := semantics.pure_inv returned
    cases state
    obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
      WriteNativeStep (WriteEffects.machine descriptor bytes) WriteEffects.invoke boundary.native
      0 before _ checked written
    rw [← value] at followed
    exact writes_refine_bytes descriptor bytes 0 trace
      (WriteEffects.success_writes_exact descriptor bytes 0 (by omega) trace followed) before _ observed

theorem writeAll_io_appends_journal (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (boundary : WriteJournalBoundary semantics journal)
    (descriptor : Fd) (bytes : ByteArray) (before after : world)
    (execution : semantics.execute (writeAll descriptor bytes) before (.ok ()) after) :
    journal descriptor after = journal descriptor before ++ bytes.toList := by
  unfold writeAll at execution
  split at execution
  · cases (semantics.pure_inv execution).1
  · obtain ⟨middle, checked, written, returned⟩ := semantics.bind_inv execution
    obtain ⟨value, state⟩ := semantics.pure_inv returned
    cases state
    obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
      (WriteJournalStep journal) (WriteEffects.machine descriptor bytes) WriteEffects.invoke boundary.native
      0 before _ checked written
    rw [← value] at followed
    have sent := writes_prefix_journal journal descriptor bytes 0 bytes.size trace
      (WriteEffects.success_writes_exact descriptor bytes 0 (by omega) trace followed) before _ observed
    simpa only [bytes_toList, ByteArray.size, ← Array.length_toList, List.drop_length,
      List.append_nil, List.drop_zero] using sent

/-- The queue is the byte suffix still owned by this transaction's response reader. -/
def ReadNativeStep : {α : Type} → List UInt8 → ReplyEffects.Operation α → α → List UInt8 → Prop
  | _, before, .read _, result, after =>
      match result with
      | .error _ => after = before
      | .ok bytes => before = bytes.toList ++ after

private theorem one_byte (bytes : ByteArray) (size : bytes.size = 1) :
    bytes.toList = [bytes[0]!] := by
  have length : bytes.toList.length = 1 := by
    simpa only [bytes_toList, Array.length_toList, ByteArray.size] using size
  have singleton := List.length_eq_one_iff.mp length
  obtain ⟨byte, same⟩ := singleton
  have head : bytes[0]! = byte := by
    have : bytes.toList[0]! = byte := by simp [same]
    rw [bytes_toList, Array.getElem!_toList] at this
    have index : bytes[0]! = bytes.data[0]! := by
      have bound : 0 < bytes.size := by omega
      have arrayBound : 0 < bytes.data.size := bound
      rw [getElem!_pos bytes 0 bound, getElem!_pos bytes.data 0 arrayBound]
      rfl
    exact index.trans this
  simpa [head] using same

theorem reads_refine_bytes (descriptor : Fd) (trace : List (Event ReplyEffects.Operation))
    (bytes : List UInt8) (reads : ReplyEffects.Reads descriptor trace bytes)
    (before after : List UInt8) (observed : Observes ReadNativeStep before trace after) :
    before = bytes ++ after := by
  induction reads generalizing before after with
  | empty => cases observed; rfl
  | interrupted trace bytes reads ih =>
      cases observed with
      | cons interrupted rest =>
          change _ = before at interrupted
          subst interrupted
          exact ih _ _ rest
  | byte chunk trace bytes size reads ih =>
      cases observed with
      | cons read rest =>
          change before = chunk.toList ++ _ at read
          rw [one_byte chunk size, ih _ _ rest] at read
          exact read

/-- Native FIFO consumption determines the reply and exhausts exactly its encoded frame. -/
theorem read_refines_response (descriptor : Fd) (response : Response)
    (encoding : Response.Encoding response) (trace : List (Event ReplyEffects.Operation))
    (reply : Reply) (remaining : List UInt8)
    (execution : (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace (.ok reply))
    (observed : Observes ReadNativeStep encoding.val.toList trace remaining) :
    reply = response.reply ∧ remaining = [] := by
  obtain ⟨bytes, reads, _⟩ := ReplyEffects.read_success_provenance descriptor _ trace reply execution
  have consumed := reads_refine_bytes descriptor trace bytes reads _ _ observed
  obtain ⟨empty, exactReply⟩ := ReplyEffects.read_encoded_prefix descriptor response encoding trace reply
    execution reads consumed.symm
  exact ⟨exactReply, empty⟩

structure ReadBoundary (semantics : MonadSemantics IO (List UInt8)) : Prop where
  native : ∀ {α} {operation : ReplyEffects.Operation α} {before after result},
    semantics.execute (ReplyEffects.invoke operation) before result after →
      ReadNativeStep before operation result after

theorem read_io_refines_response (semantics : MonadSemantics IO (List UInt8))
    (runtime : Machine.LoopBoundary semantics) (boundary : ReadBoundary semantics)
    (descriptor : Fd) (response : Response) (encoding : Response.Encoding response)
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result})
    (reply : Reply) (remaining : List UInt8) (value : returned.val = .ok reply)
    (execution : semantics.execute (ReplyEffects.checked descriptor) encoding.val.toList returned remaining) :
    reply = response.reply ∧ remaining = [] := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime ReadNativeStep
    (ReplyEffects.machine descriptor) ReplyEffects.invoke boundary.native ResponseAccumulator.empty
    encoding.val.toList remaining returned execution
  rw [value] at followed
  exact read_refines_response descriptor response encoding trace reply remaining followed observed

/-- A request's checked bytes produce one exact server command under arbitrary read fragmentation. -/
theorem request_frames_exact (request : Request) (encoding : Request.Encoding request)
    (framer : Framer) (frames : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty request.encode framer frames) :
    frames = #[encoding.frame] ∧ framer.pending.isEmpty = true ∧
      parseRequestBytes encoding.frame = .ok request := by
  have exactBytes := Framer.delivered_exact delivered
  have framesEq := encoding.frames
  have pending := encoding.pending
  rw [exactBytes] at framesEq pending
  exact ⟨framesEq, pending, encoding.parsed⟩

/-- A consumed prefix of one checked request cannot frame a different command. -/
theorem request_prefix_frames (request : Request) (encoding : Request.Encoding request)
    (consumed suffix : ByteArray) (bytes : consumed ++ suffix = request.encode)
    (framer : Framer) (frames : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed framer frames) :
    frames = #[] ∨ frames = #[encoding.frame] := by
  have batch := Framer.delivered_exact delivered
  have valid : (Framer.empty.feed consumed).error = none := by rw [batch]
  have all := encoding.frames
  rw [← bytes, Framer.feed_append _ _ _ valid, batch] at all
  change frames ++ (framer.feed suffix).frames = #[encoding.frame] at all
  rcases Array.append_eq_singleton_iff.mp all with ⟨empty, _⟩ | ⟨single, _⟩
  · exact Or.inl empty
  · exact Or.inr single

theorem request_prefix_parses (request : Request) (encoding : Request.Encoding request)
    (consumed suffix : ByteArray) (bytes : consumed ++ suffix = request.encode)
    (framer : Framer) (frames : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed framer frames)
    (frame : ByteArray) (member : frame ∈ frames) : parseRequestBytes frame = .ok request := by
  rcases request_prefix_frames request encoding consumed suffix bytes framer frames delivered with empty | single
  · simp [empty] at member
  · rw [single] at member
    have same : frame = encoding.frame := by simpa using member
    rw [same]
    exact encoding.parsed

theorem request_frame_exhausts_encoding (request : Request) (encoding : Request.Encoding request)
    (consumed suffix : ByteArray) (bytes : consumed ++ suffix = request.encode)
    (framer : Framer) (frames : Array ByteArray)
    (delivered : Framer.Delivered Framer.empty consumed framer frames)
    (frame : ByteArray) (member : frame ∈ frames) :
    suffix.isEmpty = true ∧ framer.pending.isEmpty = true := by
  have single : frames = #[encoding.frame] := by
    rcases request_prefix_frames request encoding consumed suffix bytes framer frames delivered with empty | single
    · simp [empty] at member
    · exact single
  have batch := Framer.delivered_exact delivered
  have valid : (Framer.empty.feed consumed).error = none := by rw [batch]
  have all := encoding.frames
  have pending := encoding.pending
  have noError := encoding.framing
  rw [← bytes, Framer.feed_append _ _ _ valid, batch] at all pending noError
  change frames ++ (framer.feed suffix).frames = #[encoding.frame] at all
  have count := congrArg Array.size all
  rw [single, Array.size_append, Array.size_singleton] at count
  have size : (framer.feed suffix).frames.size = 0 := by omega
  exact Framer.feed_empty_output framer suffix noError (Array.size_eq_zero_iff.mp size) pending

/-- Per-descriptor receive journals are append-only while the reader owns that endpoint. -/
def ReadJournalStep (journal : Fd → world → List UInt8) :
    {α : Type} → world → ReplyEffects.Operation α → α → world → Prop
  | _, before, .read descriptor, result, after =>
      match result with
      | .error _ => journal descriptor after = journal descriptor before
      | .ok bytes => journal descriptor after = journal descriptor before ++ bytes.toList

structure ReadJournalBoundary (semantics : MonadSemantics IO world)
    (journal : Fd → world → List UInt8) : Prop where
  native : ∀ {α} {operation : ReplyEffects.Operation α} {before after result},
    semantics.execute (ReplyEffects.invoke operation) before result after →
      ReadJournalStep journal before operation result after

structure ReadFrameBoundary (semantics : MonadSemantics IO world)
    (observation : world → value) : Prop where
  native : ∀ {α} {operation : ReplyEffects.Operation α} {before after result},
    semantics.execute (ReplyEffects.invoke operation) before result after →
      observation after = observation before

theorem read_io_preserves_observation (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (observation : world → value)
    (boundary : ReadFrameBoundary semantics observation) (descriptor : Fd) (before after : world)
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result})
    (execution : semantics.execute (ReplyEffects.checked descriptor) before returned after) :
    observation after = observation before := by
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines semantics runtime
    (fun before _ _ after => observation after = observation before)
    (ReplyEffects.machine descriptor) ReplyEffects.invoke boundary.native ResponseAccumulator.empty
    before after returned execution
  exact observes_preserves _ (fun state => observation state = observation before)
    (fun previous step => step.trans previous) rfl observed

theorem reads_append_journal (journal : Fd → world → List UInt8) (descriptor : Fd)
    (trace : List (Event ReplyEffects.Operation)) (bytes : List UInt8)
    (reads : ReplyEffects.Reads descriptor trace bytes) (before after : world)
    (observed : Observes (ReadJournalStep journal) before trace after) :
    journal descriptor after = journal descriptor before ++ bytes := by
  induction reads generalizing before after with
  | empty => cases observed; simp
  | interrupted trace bytes reads ih =>
      cases observed with
      | cons interrupted rest =>
        change journal descriptor _ = journal descriptor before at interrupted
        rw [ih _ _ rest, interrupted]
  | byte chunk trace bytes size reads ih =>
      cases observed with
      | cons consumed rest =>
        change journal descriptor _ = journal descriptor before ++ chunk.toList at consumed
        rw [ih _ _ rest, consumed, one_byte chunk size, List.append_assoc]
        rfl

theorem read_io_appends_journal (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (boundary : ReadJournalBoundary semantics journal) (descriptor : Fd)
    (before after : world)
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result})
    (reply : Reply) (value : returned.val = .ok reply)
    (execution : semantics.execute (ReplyEffects.checked descriptor) before returned after) :
    ∃ bytes, journal descriptor after = journal descriptor before ++ bytes ∧
      ResponseAccumulator.empty.parse bytes = .ok reply := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
    (ReadJournalStep journal) (ReplyEffects.machine descriptor) ReplyEffects.invoke boundary.native
    ResponseAccumulator.empty before after returned execution
  rw [value] at followed
  obtain ⟨bytes, reads, parsed⟩ := ReplyEffects.read_success_provenance descriptor _ trace reply followed
  exact ⟨bytes, reads_append_journal journal descriptor trace bytes reads before after observed, parsed⟩

/-- FIFO causality works even when the peer's write has not returned: a successful
reader must consume the complete checked response, not a proper written prefix. -/
theorem read_io_from_written_prefix (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (journal : Fd → world → List UInt8)
    (boundary : ReadJournalBoundary semantics journal) (descriptor : Fd)
    (before after : world) (baseline produced emitted notEmitted : List UInt8)
    (response : Response) (encoding : Response.Encoding response)
    (emptyEpoch : journal descriptor before = baseline)
    (fifo : (journal descriptor after).IsPrefix produced)
    (producer : produced = baseline ++ emitted)
    (checkedPrefix : emitted ++ notEmitted = encoding.val.toList)
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result})
    (reply : Reply) (value : returned.val = .ok reply)
    (execution : semantics.execute (ReplyEffects.checked descriptor) before returned after) :
    reply = response.reply ∧ journal descriptor after = baseline ++ encoding.val.toList ∧
      produced = journal descriptor after ∧ notEmitted = [] := by
  obtain ⟨bytes, received, parsed⟩ := read_io_appends_journal semantics runtime journal boundary descriptor
    before after returned reply value execution
  rw [emptyEpoch] at received
  obtain ⟨pending, fifo⟩ := fifo
  rw [received, producer, List.append_assoc] at fifo
  have emittedExact : bytes ++ pending = emitted := List.append_cancel_left fifo
  have encodedExact : bytes ++ (pending ++ notEmitted) = encoding.val.toList := by
    rw [← List.append_assoc, emittedExact, checkedPrefix]
  have encoded := encoding.property.2
  change ResponseAccumulator.empty.parse encoding.val.toList = .ok response.reply at encoded
  rw [← encodedExact] at encoded
  obtain ⟨finished, same⟩ := ResponseAccumulator.parse_success_prefix _ _ _ _ _ parsed encoded
  have empty : pending = [] ∧ notEmitted = [] := by simpa using finished
  obtain ⟨pendingEmpty, unwrittenEmpty⟩ := empty
  rw [finished, List.append_nil] at encodedExact
  have exactJournal := received.trans (congrArg (baseline ++ ·) encodedExact)
  refine ⟨same, exactJournal, ?_, unwrittenEmpty⟩
  rw [producer, ← emittedExact, pendingEmpty, List.append_nil, ← received]

structure WriteFrameBoundary (semantics : MonadSemantics IO world)
    (observation : world → value) : Prop where
  native : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
    semantics.execute (WriteEffects.invoke operation) before result after →
      observation after = observation before

theorem read_io_from_send_prefix (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (received sent : Fd → world → List UInt8)
    (reads : ReadJournalBoundary semantics received) (clientDescriptor serverDescriptor : Fd)
    (before after writerBefore writerAfter : world)
    (response : Response) (bytes : ByteArray) (sendTrace : List (Event SendEffects.Operation))
    (sending : InvokesWhere (SendEffects.Operation.Writes serverDescriptor bytes)
      (SendEffects.program serverDescriptor response) sendTrace)
    (writeTrace : List (Event WriteEffects.Operation)) (offset : Nat)
    (written : WriteEffects.Writes serverDescriptor bytes 0 writeTrace offset)
    (observed : Observes (WriteJournalStep sent) writerBefore writeTrace writerAfter)
    (baseline : sent serverDescriptor writerBefore = received clientDescriptor before)
    (fifo : (received clientDescriptor after).IsPrefix (sent serverDescriptor writerAfter))
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine clientDescriptor).Executes ResponseAccumulator.empty trace result})
    (reply : Reply) (value : returned.val = .ok reply)
    (execution : semantics.execute (ReplyEffects.checked clientDescriptor) before returned after) :
    reply = response.reply ∧ sent serverDescriptor writerAfter = received clientDescriptor after ∧
      ∃ encoding : Response.Encoding response,
        received clientDescriptor after = received clientDescriptor before ++ encoding.val.toList ∧
        encoding.val.toList.drop offset = [] := by
  obtain ⟨encoding, _, output⟩ := send_prefix_journal sent serverDescriptor response bytes sendTrace
    sending writeTrace offset written writerBefore writerAfter observed
  obtain ⟨input, consumed, parsed⟩ := read_io_appends_journal semantics runtime received reads clientDescriptor
    before after returned reply value execution
  obtain ⟨pending, queued⟩ := fifo
  rw [← queued, consumed, baseline, List.append_assoc, List.append_assoc] at output
  have complete : input ++ (pending ++ encoding.val.toList.drop offset) = encoding.val.toList :=
    List.append_cancel_left output
  have encoded := encoding.property.2
  change ResponseAccumulator.empty.parse encoding.val.toList = .ok response.reply at encoded
  rw [← complete] at encoded
  obtain ⟨finished, same⟩ := ResponseAccumulator.parse_success_prefix _ _ _ _ _ parsed encoded
  obtain ⟨pendingEmpty, suffixEmpty⟩ := List.append_eq_nil_iff.mp finished
  rw [finished, List.append_nil] at complete
  refine ⟨same, ?_, encoding, ?_, suffixEmpty⟩
  · simpa only [pendingEmpty, List.append_nil] using queued.symm
  · exact consumed.trans (congrArg (received clientDescriptor before ++ ·) complete)

theorem writeAll_preserves_observation (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (observation : world → value)
    (boundary : WriteFrameBoundary semantics observation)
    (descriptor : Fd) (bytes : ByteArray) (before after : world)
    (execution : semantics.execute (writeAll descriptor bytes) before (.ok ()) after) :
    observation after = observation before := by
  unfold writeAll at execution
  split at execution
  · cases (semantics.pure_inv execution).1
  · obtain ⟨middle, checked, written, returned⟩ := semantics.bind_inv execution
    obtain ⟨_, unchanged⟩ := semantics.pure_inv returned
    cases unchanged
    obtain ⟨trace, _, observed⟩ := Machine.interpret_refines semantics runtime
      (fun first _ _ last => observation last = observation first)
      (WriteEffects.machine descriptor bytes) WriteEffects.invoke boundary.native
      0 before _ checked written
    exact observes_preserves _ (fun state => observation state = observation before)
      (fun h step => step.trans h) rfl observed

private theorem response_release_false (response : Response)
    (reply : Reply) (same : reply = response.reply)
    (accepted : checkReply (.release token) reply = .ok (.release false)) :
    response = .release false := by
  have releaseReply := (checkReply_release_exact token reply false).mp accepted
  rw [same] at releaseReply
  cases response with
  | ok => simp [Response.reply] at releaseReply
  | registered token => simp [Response.reply] at releaseReply
  | error error => simp [Response.reply] at releaseReply
  | release alive => simpa [Response.reply] using releaseReply

/--
The successful caller-side RELEASE result denotes the exact supervisor-side
retirement, using actual response bytes and that response's checked send prefix.
The request argument is shared with the framed command, not selected by reply
text; an OK response from a different transaction cannot satisfy this statement.
-/
theorem release_exchange_refines_retirement
    (semantics : MonadSemantics IO (List UInt8)) (runtime : Machine.LoopBoundary semantics)
    (boundary : ReadBoundary semantics) (names : Ownership.KernelNames)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (entry : BoundProcessGroup) (lease : Nat) (response : Response)
    (encoding : Response.Encoding response)
    (serverBefore serverAfter : Ownership.KernelState)
    (serverTrace : List (Event (CustodyEffects.Operation daemonPid)))
    (returned : {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result})
    (reply : Reply) (remaining : List UInt8)
    (lookup : inventory.findToken? token = some entry)
    (owned : serverBefore.pidfds entry.leaderHandle = some lease)
    (reaped : serverBefore.rootReaped (names.groupOfLease lease) = true)
    (sent : InvokesWhere (CustodyEffects.Operation.Sends descriptor response)
      (CustodyEffects.program descriptor inventory (.release token)) serverTrace)
    (observed : Observes (Ownership.CustodyNativeStep names) serverBefore serverTrace serverAfter)
    (value : returned.val = .ok reply)
    (received : semantics.execute (ReplyEffects.checked descriptor) encoding.val.toList returned remaining)
    (accepted : checkReply (.release token) reply = .ok (.release false)) :
    remaining = [] ∧ ∃ next, entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, next) ∧
      serverAfter.rootReaped (names.groupOfLease lease) = true ∧
      serverAfter.groupAlive (names.groupOfLease lease) = false ∧ serverAfter.leaseRetired lease = true := by
  obtain ⟨same, empty⟩ := read_io_refines_response semantics runtime boundary descriptor response encoding
    returned reply remaining value received
  have responseExact := response_release_false response reply same accepted
  subst response
  exact ⟨empty, Ownership.release_response_refines_retirement names descriptor inventory token entry lease
    serverBefore serverAfter serverTrace lookup owned reaped sent observed⟩

end Process.Channel
