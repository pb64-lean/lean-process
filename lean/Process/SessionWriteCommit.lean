module

public import Process.SessionScript
public import Process.ControlObservation
public import Process.SessionInterleaving
import all Process.SessionDuplex
import all Process.SessionScript
import all ProcessGuard.Posix

public section

namespace Process.SessionWriteCommit

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

/-- A response writer suspended at its current raw write. Earlier calls have
returned; the current call may have committed bytes without returning. -/
structure Writer (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world) where
  response : Response
  readyAt : world
  calledAt : world
  custodyTrace : List (Event (CustodyEffects.Operation daemonPid))
  responding : InvokesWhere (CustodyEffects.Operation.Sends descriptor response)
    (CustodyEffects.program descriptor inventory command) custodyTrace
  executed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
    io.execute (CustodyEffects.invoke operation) first result last) before custodyTrace readyAt
  payload : ByteArray
  sendTrace : List (Event SendEffects.Operation)
  sending : InvokesWhere (SendEffects.Operation.Writes descriptor payload)
    (SendEffects.program descriptor response) sendTrace
  writeTrace : List (Event WriteEffects.Operation)
  offset : Nat
  count : Nat
  writing : (WriteEffects.machine descriptor payload).Invokes 0 writeTrace
    (.write descriptor payload offset count)
  observed : Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
    io.execute (WriteEffects.invoke operation) first result last) readyAt writeTrace calledAt

theorem Writer.before_commit (io : MonadSemantics IO world) (journal : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary io journal) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : Writer io descriptor inventory command before) :
    ∃ encoding : Response.Encoding writer.response, writer.payload = encoding.val ∧
      journal descriptor writer.calledAt = journal descriptor writer.readyAt ++ encoding.val.toList.take writer.offset := by
  obtain ⟨encoding, payload, _⟩ := SendEffects.write_has_encoding descriptor writer.response writer.payload
    writer.sendTrace writer.sending
  obtain ⟨_, _, _, _, written⟩ := Channel.write_invocation_prefix descriptor descriptor writer.payload writer.payload
    0 writer.offset writer.count writer.writeTrace writer.writing
  have native : Observes (Channel.WriteJournalStep journal) writer.readyAt writer.writeTrace writer.calledAt := by
    have convert : ∀ first last trace,
        Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
          io.execute (WriteEffects.invoke operation) first result last) first trace last →
        Observes (Channel.WriteJournalStep journal) first trace last := by
      intro first last trace observed
      induction observed with
      | nil => exact .nil
      | cons step rest ih => exact .cons (writes.native step) ih
    exact convert _ _ _ writer.observed
  have conservation := Channel.writes_prefix_journal journal descriptor writer.payload 0 writer.offset
    writer.writeTrace written writer.readyAt writer.calledAt native
  refine ⟨encoding, payload, ?_⟩
  apply List.append_cancel_right (bs := encoding.val.toList.drop writer.offset)
  simpa only [payload, List.drop_zero, List.append_assoc, List.take_append_drop] using conservation

theorem raw_write_commit_slice (view : SessionSource.DuplexView world) (clientEndpoint serverEndpoint : Nat)
    (descriptor : Fd) (bytes : ByteArray) (offset count : Nat) (result : SysResult USize)
    (before after : world) (representable : offset < USize.size)
    (committed : Commit (.write .server descriptor bytes (USize.ofNat offset) (USize.ofNat count)) result
      (Journals.observe view clientEndpoint serverEndpoint before)
      (Journals.observe view clientEndpoint serverEndpoint after)) :
    ∃ emitted remaining,
      view.sent serverEndpoint after = view.sent serverEndpoint before ++ emitted ∧
      emitted ++ remaining = bytes.toList.drop offset := by
  cases result with
  | error error =>
    have same := congrArg Journals.serverSent committed
    exact ⟨[], bytes.toList.drop offset, by simpa only [Journals.observe, List.append_nil] using same, rfl⟩
  | ok written =>
    obtain ⟨_, _, same⟩ := committed
    have emitted := congrArg Journals.serverSent same
    have index : (USize.ofNat offset).toNat = offset := USize.toNat_ofNat_of_lt representable
    refine ⟨(bytes.toList.drop offset).take written.toNat, (bytes.toList.drop offset).drop written.toNat, ?_,
      List.take_append_drop _ _⟩
    simpa only [Journals.observe, Journals.appendSent, index] using emitted

/-- The emitted bytes remain a prefix of the checked response at the native
commit point; no return from the suspended write is required. -/
theorem Writer.committed_prefix (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (journal : Fd → world → List UInt8) (descriptor : Fd)
    (sent : ∀ state, journal descriptor state = view.sent serverEndpoint state)
    (writes : Channel.WriteJournalBoundary (io .server) journal)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : Writer (io .server) descriptor inventory command before)
    (token : Nat) (result : SysResult USize) (commitBefore commitAfter : world)
    (representable : writer.offset < USize.size)
    (quiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint writer.calledAt)
    (committed : native.committed
      (.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))
      token result commitBefore commitAfter) :
    ∃ encoding : Response.Encoding writer.response, ∃ emitted remaining,
      view.sent serverEndpoint commitAfter = view.sent serverEndpoint writer.readyAt ++ emitted ∧
      emitted ++ remaining = encoding.val.toList := by
  obtain ⟨encoding, payload, prior⟩ := writer.before_commit (io .server) journal writes descriptor inventory command before
  rw [sent, sent] at prior
  obtain ⟨slice, remaining, appended, suffix⟩ := raw_write_commit_slice view clientEndpoint serverEndpoint descriptor
    writer.payload writer.offset writer.count result commitBefore commitAfter representable (native.commit_bytes committed)
  refine ⟨encoding, encoding.val.toList.take writer.offset ++ slice, remaining, ?_, ?_⟩
  · rw [appended, quiet, prior, List.append_assoc]
  · rw [List.append_assoc, suffix, payload, List.take_append_drop]

theorem Writer.committed_prefix_during_peer (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (ambient : world → world → Prop)
    (silent : ∀ before after, ambient before after →
      Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before)
    (journal : Fd → world → List UInt8) (descriptor : Fd)
    (sent : ∀ state, journal descriptor state = view.sent serverEndpoint state)
    (writes : Channel.WriteJournalBoundary (io .server) journal)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : Writer (io .server) descriptor inventory command before)
    (token : Nat) (result : SysResult USize) (commitBefore commitAfter : world)
    (representable : writer.offset < USize.size)
    (peerBefore peerAfter : SessionInterleaving.Cursor world α)
    (allowed : peerBefore.Allowed .client)
    (peers : SessionInterleaving.PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient
      .client peerBefore writer.calledAt peerAfter commitBefore)
    (committed : native.committed
      (.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))
      token result commitBefore commitAfter) :
    ∃ encoding : Response.Encoding writer.response, ∃ emitted remaining,
      view.sent serverEndpoint commitAfter = view.sent serverEndpoint writer.readyAt ++ emitted ∧
      emitted ++ remaining = encoding.val.toList := by
  have quiet := (SessionInterleaving.peer_history_preserves_sent io view process clientEndpoint serverEndpoint
    native auxiliary ambient silent .client peerBefore peerAfter writer.calledAt commitBefore allowed peers).2
  exact writer.committed_prefix io view process clientEndpoint serverEndpoint native journal descriptor sent writes
    inventory command before token result commitBefore commitAfter representable quiet committed

end Process.SessionWriteCommit
