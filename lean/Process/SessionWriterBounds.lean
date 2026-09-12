module

public import Process.SessionEpochStart
public import Process.SessionWriteCommit
public import Process.SessionOrigins
import all Process.SessionServerOutput
import all Process.FrameResponseSource
import all ProcessGuard.CustodyEffects
import all ProcessGuard.ControlEffects
import all Process.SessionDuplex
import all Process.SessionOrigins

public section

namespace Process.SessionWriterBounds

open Process.Effect ProcessGuard ProcessGuard.Posix
open Process.SessionDuplex

theorem final_prefix_unselected (selected : ∀ {β}, Op β → Bool) (program : Program Op α)
    (final : FrameResponseSource.FinalCalls selected program) (trace : List (Event Op))
    (predicate : ∀ {β}, Op β → Prop) (invoked : InvokesWhere predicate program trace) :
    ∀ event ∈ trace, selected event.operation = false := by
  induction invoked with
  | here => simp
  | @step β next tail operation value remaining ih =>
    intro event member
    rcases List.mem_cons.mp member with same | member
    · subst event
      have no : selected operation ≠ true := by
        intro chosen
        obtain ⟨value, done⟩ := final.1 chosen value
        rw [done] at remaining
        cases remaining
      cases same : selected operation with
      | false => rfl
      | true => exact False.elim (no same)
    · exact ih (final.2 value) event member

theorem Writer.preserves_output_before_send (io : MonadSemantics IO world)
    (observe : world → value) (native : SessionServerOutput.SilentNative io observe)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory request before) : observe writer.readyAt = observe before := by
  have silent := final_prefix_unselected FrameResponseSource.custodySend _
    (FrameResponseSource.custody_sends_are_final descriptor inventory request) writer.custodyTrace _ writer.responding
  apply SessionServerOutput.silent_observations_preserve io observe native writer.custodyTrace _ before writer.readyAt writer.executed
  intro event member
  have selected := silent event member
  cases event with
  | mk α operation result =>
    cases operation <;> first | trivial | cases selected

theorem direct_frame_preserves_output_before_send (io : MonadSemantics IO world)
    (observe : world → value) (native : SessionServerOutput.SilentNative io observe)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) (response : Response)
    (trace : List (Event (ControlEffects.Operation daemonPid))) (before after : world)
    (invoked : Invokes (ControlEffects.frame descriptor state bytes) trace (.send descriptor response))
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation) first result last) before trace after) :
    observe after = observe before := by
  have silent := final_prefix_unselected FrameResponseSource.responseTransaction _
    (FrameResponseSource.frame_response_transactions_are_final descriptor state bytes) trace (fun _ => True)
    (SessionOrigins.invokes_where _ _ _ _ invoked trivial)
  apply SessionServerOutput.control_silent_preserves io observe native trace _ before after observed
  intro event member
  have selected := silent event member
  cases event with
  | mk α operation result =>
    cases operation <;> first | trivial | cases selected

theorem observations_ordered (io : MonadSemantics IO world) (position : world → Nat)
    (ordered : ∀ {α} {action : IO α} {before after result}, io.execute action before result after → position before ≤ position after)
    (invoke : ∀ {β}, Op β → IO β) (before after : world) (trace : List (Event Op))
    (observed : Observes (fun first operation result last => io.execute (invoke operation) first result last) before trace after) :
    position before ≤ position after := by
  induction observed with
  | nil => exact Nat.le_refl _
  | cons first rest ih => exact Nat.le_trans (ordered first) ih

theorem raw_invocation_ordered (io : MonadSemantics IO world) (position : world → Nat)
    (ordered : ∀ {α} {action : IO α} {before after result}, io.execute action before result after → position before ≤ position after)
    (script : Process.SessionScript.Script α) (operation : RawOperation β) (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io script operation before calledAt) : position before ≤ position calledAt := by
  induction script generalizing β before calledAt with
  | pure | auxiliary => exact False.elim invoked
  | native actual => exact invoked.2 ▸ Nat.le_refl _
  | bind action next ihAction ihNext =>
    rcases invoked with first | ⟨value, middle, earlier, following⟩
    · exact ihAction operation before calledAt first
    · exact Nat.le_trans (ordered earlier) (ihNext value operation middle calledAt following)
  | program source invoke ih | machine source invoke initial ih =>
    obtain ⟨γ, selected, trace, enteredAt, _, observed, nested⟩ := invoked
    exact Nat.le_trans (observations_ordered io position ordered (fun operation => (invoke operation).interpret) before enteredAt trace observed)
      (ih selected operation enteredAt calledAt nested)

theorem dispatch_read (io : MonadSemantics IO world) (descriptor : Fd)
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (dispatch : ControlObservation.RequestDispatch io descriptor initial started) :
    ∃ chunk, dispatch.frames = (dispatch.state.framer.feed chunk).frames ∧
      io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - dispatch.state.framer.pendingSize)))
        dispatch.before (.ok chunk) dispatch.readAt := by
  obtain ⟨_, _, chunk, _, same, trace⟩ := ControlEffects.Receive.frames_invocation_source descriptor descriptor dispatch.state
    dispatch.state.control dispatch.frames dispatch.receiveTrace dispatch.receiving
  have observed := dispatch.received
  rw [trace] at observed
  cases observed with
  | cons read done => cases done; exact ⟨chunk, same, read⟩

theorem dispatch_first (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io sent)
    (descriptor : Fd) (native : SessionServerOutput.SilentNative io (sent descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (dispatch : ControlObservation.RequestDispatch io descriptor initial started)
    (atMostOne : dispatch.frames.size ≤ 1) :
    dispatch.frames.size = 1 ∧ sent descriptor dispatch.dispatchAt = sent descriptor dispatch.readAt := by
  obtain ⟨packets, current, _, selected, _, output⟩ := SessionServerOutput.frames_prefix_appends_packets io runtime sent writes descriptor native
    dispatch.frames (0, dispatch.state.control) dispatch.frameTrace (.dispatch descriptor dispatch.current dispatch.selected)
    dispatch.readAt dispatch.dispatchAt dispatch.selecting dispatch.framed
  obtain ⟨_, _, element⟩ := selected
  have bound : packets.length < dispatch.frames.size := by
    simpa only [Nat.zero_add] using (Array.getElem_of_getElem? element).choose
  have none : packets = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨by omega, by simpa only [none, List.flatMap_nil, List.append_nil] using output⟩

theorem SendOrigin.before_commit (io : MonadSemantics IO world) (journal : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary io journal) (descriptor : Fd) (response : Response)
    (operation : RawOperation α) (before calledAt : world)
    (sender : SessionOrigins.SendOrigin io descriptor response operation before calledAt) :
    ∃ encoding : Response.Encoding response, sender.payload = encoding.val ∧
      journal descriptor calledAt = journal descriptor before ++ encoding.val.toList.take sender.writer.offset := by
  obtain ⟨encoding, payload, _⟩ := SendEffects.write_has_encoding descriptor response sender.payload sender.trace sender.sending
  obtain ⟨_, _, _, _, written⟩ := Channel.write_invocation_prefix descriptor descriptor sender.payload sender.payload
    0 sender.writer.offset sender.writer.count sender.writer.trace sender.writer.writing
  have observed : Observes (Channel.WriteJournalStep journal) before sender.writer.trace calledAt := by
    have convert : ∀ first last trace,
        Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
          io.execute (WriteEffects.invoke operation) first result last) first trace last →
        Observes (Channel.WriteJournalStep journal) first trace last := by
      intro first last trace source
      induction source with
      | nil => exact .nil
      | cons step rest ih => exact .cons (writes.native step) ih
    exact convert _ _ _ sender.writer.observed
  have conservation := Channel.writes_prefix_journal journal descriptor sender.payload 0 sender.writer.offset
    sender.writer.trace written before calledAt observed
  refine ⟨encoding, payload, ?_⟩
  apply List.append_cancel_right (bs := encoding.val.toList.drop sender.writer.offset)
  simpa only [payload, List.drop_zero, List.append_assoc, List.take_append_drop] using conservation

theorem SendOrigin.committed_prefix (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (journal : Fd → world → List UInt8) (descriptor : Fd)
    (sent : ∀ state, journal descriptor state = view.sent serverEndpoint state)
    (writes : Channel.WriteJournalBoundary (io .server) journal) (response : Response)
    (operation : RawOperation (SysResult USize)) (before calledAt : world)
    (sender : SessionOrigins.SendOrigin (io .server) descriptor response operation before calledAt)
    (token : Nat) (result : SysResult USize) (commitBefore commitAfter : world)
    (representable : sender.writer.offset < USize.size)
    (quiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint calledAt)
    (committed : native.committed operation token result commitBefore commitAfter) :
    ∃ encoding : Response.Encoding response, ∃ emitted remaining,
      view.sent serverEndpoint commitAfter = view.sent serverEndpoint before ++ emitted ∧
      emitted ++ remaining = encoding.val.toList := by
  obtain ⟨encoding, payload, prior⟩ := SendOrigin.before_commit (io .server) journal writes descriptor response operation before calledAt sender
  rw [sent, sent] at prior
  have exactCommit : native.committed (.write .server descriptor sender.payload (USize.ofNat sender.writer.offset)
      (USize.ofNat sender.writer.count)) token result commitBefore commitAfter := by
    rw [← eq_of_heq sender.writer.same]
    exact committed
  obtain ⟨slice, remaining, appended, suffix⟩ := SessionWriteCommit.raw_write_commit_slice view clientEndpoint serverEndpoint descriptor
    sender.payload sender.writer.offset sender.writer.count result commitBefore commitAfter representable (native.commit_bytes exactCommit)
  refine ⟨encoding, encoding.val.toList.take sender.writer.offset ++ slice, remaining, ?_, ?_⟩
  · rw [appended, quiet, prior, List.append_assoc]
  · simp only [List.append_assoc, suffix, payload, List.take_append_drop]

end Process.SessionWriterBounds
