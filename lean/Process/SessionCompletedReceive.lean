module

public import Process.SessionServerStack
public import Process.SessionServerOutput
import all Process.SessionScript
import all Process.InvocationTreeSource
import all Process.SessionDuplex
import all ProcessGuard.Posix
import all ProcessGuard.ControlEffects

public section

namespace Process.SessionCompletedReceive

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

private theorem frames_continue (descriptor : Fd)
    (state next : ControlEffects.Receive.State daemonPid) (frames : Array ByteArray)
    (earlier later : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (handled : {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes
      (0, state.control) trace value})
    (invoked : Invokes (ControlEffects.Receive.program descriptor state) earlier
      (.frames descriptor state.control frames))
    (executed : Executes (ControlEffects.Receive.program descriptor state)
      (earlier ++ ⟨_, .frames descriptor state.control frames, handled⟩ :: later) (.consumed next)) :
    handled.val = .continue next.control ∧ later = [] ∧
      ∃ bytes, earlier = [⟨_, .read descriptor
        (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩] ∧
        next.framer = (state.framer.feed bytes).framer := by
  have selected := SessionOrigins.invokes_where _ _ _
    (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames) invoked ⟨rfl, rfl, rfl⟩
  have notFull : (controlBufferSize - state.framer.pendingSize == 0) = false := by
    cases full : (controlBufferSize - state.framer.pendingSize == 0)
    · rfl
    · simp only [ControlEffects.Receive.program, full, ↓reduceIte,
        ControlEffects.Receive.fail] at selected
      cases selected with
      | here impossible => cases impossible
      | step remaining => cases remaining
  obtain ⟨_, _, bytes, nonempty, framesEq, rfl⟩ :=
    ControlEffects.Receive.frames_invocation_source descriptor descriptor state state.control frames earlier selected
  subst frames
  simp only [ControlEffects.Receive.program, notFull,
    List.cons_append, List.nil_append] at executed
  cases executed with
    | call executed =>
      dsimp only at executed
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte] at executed
      cases executed with
      | call executed =>
        dsimp only at executed
        split at executed
        · cases executed
        · rename_i control continued
          split at executed
          · cases executed
            exact ⟨continued, rfl, bytes, rfl, rfl⟩
          all_goals cases executed with | call executed => cases executed

private def isSend : {α : Type} → ControlEffects.Receive.Operation daemonPid α → Bool
  | _, .send _ _ => true
  | _, _ => false

private def eventIsSend (event : Event (ControlEffects.Receive.Operation daemonPid)) : Bool :=
  isSend event.operation

private theorem consumed_no_send (descriptor actual : Fd)
    (state next : ControlEffects.Receive.State daemonPid) (response : Response)
    (earlier later : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (sent : CustodyEffects.Checked (SendEffects.program actual response))
    (executed : Executes (ControlEffects.Receive.program descriptor state)
      (earlier ++ ⟨_, .send actual response, sent⟩ :: later) (.consumed next)) : False := by
  rcases ControlEffects.Receive.consumed_frames descriptor state next _ executed with
    ⟨_, same⟩ | ⟨bytes, handled, _, _, _, _, same⟩
  · have member : (⟨_, .send actual response, sent⟩ : Event (ControlEffects.Receive.Operation daemonPid)) ∈
        earlier ++ ⟨_, .send actual response, sent⟩ :: later := by simp
    rw [same] at member
    have marked : true ∈ ([⟨_, .read descriptor
        (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .error Errno.interrupted⟩] :
          List (Event (ControlEffects.Receive.Operation daemonPid))).map eventIsSend :=
      List.mem_map_of_mem (f := eventIsSend) member
    simp [eventIsSend, isSend] at marked
  · have member : (⟨_, .send actual response, sent⟩ : Event (ControlEffects.Receive.Operation daemonPid)) ∈
        earlier ++ ⟨_, .send actual response, sent⟩ :: later := by simp
    rw [same] at member
    have marked := List.mem_map_of_mem (f := eventIsSend) member
    simp [eventIsSend, isSend] at marked

private def rawIsRead : {α : Type} → RawOperation α → Bool
  | _, .read _ _ _ => true
  | _, .write _ _ _ _ _ => false

structure Frames (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world) where
  bytes : ByteArray
  nonempty : bytes.isEmpty = false
  readAt : world
  read : io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
    before (.ok bytes) readAt
  invocation : Nat
  handled : {value // ∃ trace, (ControlEffects.Frames.machine descriptor (state.framer.feed bytes).frames).Executes
    (0, state.control) trace value}
  returned : tree.returned invocation
    (ControlEffects.Frames.run descriptor state.control (state.framer.feed bytes).frames 0) readAt handled after
  entered : tree.entered invocation
    (ControlEffects.Frames.run descriptor state.control (state.framer.feed bytes).frames 0)
    operation token readAt calledAt
  continued : handled.val = .continue next.control
  nextFramer : next.framer = (state.framer.feed bytes).framer

theorem completed_write_has_frames (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt →
        entry.calls action target token before calledAt)
    (descriptor : Fd) (state next : ControlEffects.Receive.State daemonPid)
    (invocation : Nat) (before after calledAt : world)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state))
    (returned : tree.returned invocation ((ControlEffects.Receive.program descriptor state).interpret
      ControlEffects.Receive.invoke) before received after)
    (actual : Fd) (payload : ByteArray) (offset count : USize) (token : Nat)
    (entered : tree.entered invocation ((ControlEffects.Receive.program descriptor state).interpret
      ControlEffects.Receive.invoke) (.write .server actual payload offset count) token before calledAt)
    (continued : received.val = .consumed next) :
    Nonempty (Frames io tree descriptor state next before after
      (.write .server actual payload offset count) token calledAt) := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree
    ControlEffects.Receive.invoke _ invocation before after received returned
  have executed := (run.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _).1
  rw [continued] at executed
  obtain ⟨α, operation, value, leaf, earlier, later, enteredAt, returnedAt,
    exactTrace, invoked, observed, selectedReturn, selectedEntry, suffix⟩ :=
    run.locate_checked io tree ControlEffects.Receive.invoke _ _ _ _ calledAt _ _
      (.write .server actual payload offset count) token entered
  rw [exactTrace] at executed
  cases operation with
  | read fd maximum =>
    have called := treeCalls selectedEntry
    simp only [ControlEffects.Receive.invoke, Posix.read] at called
    split at called
    · exact False.elim (entry.pure_inv called)
    ·
      change entry.calls (RawOperation.read .server fd maximum).invoke _ _ _ _ at called
      have same := (entry.native_inv rfl called).1
      have impossible := congrArg (fun operation : Sigma RawOperation =>
        rawIsRead operation.2) same
      cases impossible
  | send fd response => exact False.elim (consumed_no_send descriptor fd state next response earlier later value executed)
  | frames fd current frames =>
    have selecting := SessionOrigins.invokes_where _ _ _
      (ControlEffects.Receive.Operation.DispatchesSource fd current frames) invoked ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, bytes, nonempty, framesEq, traceEq⟩ :=
      ControlEffects.Receive.frames_invocation_source descriptor fd state current frames earlier selecting
    obtain ⟨success, rfl, sameBytes, sameTrace, nextFramer⟩ :=
      frames_continue _ state next frames earlier later value invoked executed
    cases suffix
    subst frames
    have sameRead := (List.cons.inj (sameTrace.symm.trans traceEq)).1
    cases sameRead
    rw [traceEq] at observed
    cases observed with
    | cons read done =>
      cases done
      exact ⟨⟨bytes, nonempty, enteredAt, read, leaf, value, selectedReturn, selectedEntry, success, nextFramer⟩⟩

end Process.SessionCompletedReceive
