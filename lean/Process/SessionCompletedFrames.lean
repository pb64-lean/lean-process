module

public import Process.InvocationLoopSource
public import Process.SessionCompletedReceive
import all Process.InvocationLoopSource
import all Process.SessionServerOutput
import all ProcessGuard.ControlEffects

public section

namespace Process.SessionCompletedFrames

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

private theorem exhausted_trace (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid) (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (result : ControlEffects.Outcome daemonPid) (exhausted : frames.size ≤ initial.1)
    (executed : (ControlEffects.Frames.machine descriptor frames).Executes initial trace result) :
    trace = [] ∧ result = .continue initial.2 := by
  have absent : frames[initial.1]? = none := Array.getElem?_eq_none_iff.mpr exhausted
  cases executed with
  | done finished =>
    simp only [ControlEffects.Frames.machine, absent] at finished
    cases finished
    exact ⟨rfl, rfl⟩
  | next finished remaining =>
    simp only [ControlEffects.Frames.machine, absent] at finished
    cases finished

private theorem singleton_trace (descriptor : Fd) (frames : Array ByteArray)
    (initial next : ControlEffects.State daemonPid) (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (bounded : frames.size ≤ 1) (nonempty : trace ≠ [])
    (executed : (ControlEffects.Frames.machine descriptor frames).Executes (0, initial) trace (.continue next)) :
    ∃ (bytes : ByteArray) (returned : CustodyEffects.Checked (ControlEffects.frame descriptor initial bytes)),
      frames[0]? = some bytes ∧ returned.val = .continue next ∧
      trace = [⟨_, .dispatch descriptor initial bytes, returned⟩] := by
  cases executed with
  | done finished =>
    exact False.elim (nonempty (SessionServerOutput.frames_step_done descriptor frames _ _ _ finished).1)
  | next finished remaining =>
    obtain ⟨bytes, returned, present, index, continued, same⟩ :=
      SessionServerOutput.frames_step_next descriptor frames _ _ _ finished
    have done := exhausted_trace descriptor frames _ _ _ (by simp only [index]; exact bounded) remaining
    have sameState := ControlEffects.Outcome.continue.inj done.2
    exact ⟨bytes, returned, present, by rw [continued, sameState], by simp only [same, done.1, List.append_nil]⟩

structure Frame (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io RawOperation)
    (descriptor : Fd) (frames : Array ByteArray) (initial next : ControlEffects.State daemonPid)
    (before after : world) (operation : RawOperation α) (token : Nat) (calledAt : world) where
  bytes : ByteArray
  selected : frames[0]? = some bytes
  size : frames.size = 1
  invocation : Nat
  returned : CustodyEffects.Checked (ControlEffects.frame descriptor initial bytes)
  executed : tree.returned invocation (ControlEffects.run descriptor initial bytes) before returned after
  entered : tree.entered invocation (ControlEffects.run descriptor initial bytes) operation token before calledAt
  continued : returned.val = .continue next

theorem completed_singleton_has_frame (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (descriptor : Fd) (frames : Array ByteArray) (initial next : ControlEffects.State daemonPid)
    (bounded : frames.size ≤ 1) (invocation : Nat) (before after calledAt : world)
    (handled : {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes (0, initial) trace value})
    (returned : tree.returned invocation (ControlEffects.Frames.run descriptor initial frames 0) before handled after)
    (operation : RawOperation α) (token : Nat)
    (entered : tree.entered invocation (ControlEffects.Frames.run descriptor initial frames 0) operation token before calledAt)
    (continued : handled.val = .continue next) :
    Nonempty (Frame io tree descriptor frames initial next before after operation token calledAt) := by
  obtain ⟨trace, executed, β, selected, value, leaf, earlier, later, enteredAt, returnedAt,
      split, invoked, previous, returnedLeaf, enteredLeaf, following⟩ :=
    InvocationLoopSource.returned_machine_locates_entered io tree runtime (ControlEffects.Frames.machine descriptor frames)
      ControlEffects.Frames.invoke invocation (0, initial) before after calledAt handled returned operation token entered
  rw [continued] at executed
  have nonempty : trace ≠ [] := by
    rw [split]
    simp
  obtain ⟨bytes, response, present, accepted, singleton⟩ := singleton_trace descriptor frames initial next trace bounded nonempty executed
  have lengths := congrArg List.length (split.symm.trans singleton)
  simp only [List.length_append, List.length_cons, List.length_nil] at lengths
  have prefixEmpty : earlier = [] := List.eq_nil_of_length_eq_zero (by omega)
  have suffixEmpty : later = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst earlier later
  cases previous
  cases following
  simp only [List.nil_append, List.cons.injEq, and_true] at split singleton
  have sameEvent : (⟨β, selected, value⟩ : Event (ControlEffects.Frames.Operation daemonPid)) =
      ⟨_, .dispatch descriptor initial bytes, response⟩ := by
    have same := split.symm.trans singleton
    exact List.cons.inj same |>.1
  cases sameEvent
  have positive : 0 < frames.size := (Array.getElem_of_getElem? present).choose
  exact ⟨⟨bytes, present, by omega, leaf, response, returnedLeaf, enteredLeaf, accepted⟩⟩

end Process.SessionCompletedFrames
