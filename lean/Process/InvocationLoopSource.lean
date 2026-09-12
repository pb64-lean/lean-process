module

public import Process.InvocationTreeSource
import all Process.InvocationTreeSource
import all Process.Effect

public section

namespace Process.InvocationLoopSource

open Process.Effect

variable {world state value : Type} {Op Target : Type → Type} {α : Type}

/-- A finite returned loop retains the native identity of every evaluated step.
Proof certificates do not change the recursive invocation identities. -/
inductive Evaluates (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β) :
    Nat → state → world → value → world → Prop where
  | done {id : Nat} (returned : {result // ∃ trace, Executes (machine.step current) trace result}) :
      tree.returned (tree.left id) ((machine.step current).interpret invoke) before returned after →
      returned.val = .inl result → Evaluates io tree machine invoke id current before result after
  | next {id : Nat} (returned : {result // ∃ trace, Executes (machine.step current) trace result}) :
      tree.returned (tree.left id) ((machine.step current).interpret invoke) before returned middle →
      returned.val = .inr next → Evaluates io tree machine invoke (tree.right id) next middle result after →
      Evaluates io tree machine invoke id current before result after

/-- The selected native call belongs to one step of the same loop activation. -/
inductive Entered (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (target : Target α) (token : Nat) (calledAt : world) : Nat → state → world → Prop where
  | here {id : Nat} : tree.entered (tree.left id) ((machine.step current).interpret invoke) target token before calledAt →
      Entered io tree machine invoke target token calledAt id current before
  | next {id : Nat} (returned : {result // ∃ trace, Executes (machine.step current) trace result}) :
      tree.returned (tree.left id) ((machine.step current).interpret invoke) before returned middle →
      returned.val = .inr next → Entered io tree machine invoke target token calledAt (tree.right id) next middle →
      Entered io tree machine invoke target token calledAt id current before

/-- Operational unfolding of the generic partial interpreter, preserving bind
child identities for both completed evaluation and nested native entry. -/
structure Boundary (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target) : Prop where
  returned_unfolds : ∀ {Op state value} (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
      (id : Nat) (initial : state) (before after : world)
      (returned : {result // ∃ trace, machine.Executes initial trace result}),
    tree.returned id (machine.interpret invoke initial) before returned after →
      Evaluates io tree machine invoke id initial before returned.val after
  entered_unfolds : ∀ {Op state value α} (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
      (id : Nat) (initial : state) (target : Target α) (token : Nat) (before calledAt : world),
    tree.entered id (machine.interpret invoke initial) target token before calledAt →
      Entered io tree machine invoke target token calledAt id initial before

theorem Evaluates.observations (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (id : Nat) (initial : state) (before after : world) (result : value)
    (evaluation : Evaluates io tree machine invoke id initial before result after) :
    ∃ trace, machine.Executes initial trace result ∧
      Observes (fun before operation result after => io.execute (invoke operation) before result after) before trace after := by
  induction evaluation with
  | done returned actual finished =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke _ _ _ _ returned actual
    obtain ⟨executed, observed⟩ := run.observations io tree invoke _ _ _ _ _ _
    rw [finished] at executed
    exact ⟨trace, .done executed, observed⟩
  | next returned actual continued rest ih =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke _ _ _ _ returned actual
    obtain ⟨executed, observed⟩ := run.observations io tree invoke _ _ _ _ _ _
    rw [continued] at executed
    obtain ⟨tail, followed, following⟩ := ih
    exact ⟨trace ++ tail, .next executed followed, observed.append following⟩

def Located (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β) (initial : state)
    (trace : List (Event Op)) (target : Target α) (token : Nat) (before calledAt after : world) : Prop :=
  ∃ (β : Type) (operation : Op β) (result : β) (leaf : Nat)
    (earlier later : List (Event Op)) (enteredAt returnedAt : world),
    trace = earlier ++ ⟨β, operation, result⟩ :: later ∧
    machine.Invokes initial earlier operation ∧
    Observes (fun before operation result after => io.execute (invoke operation) before result after) before earlier enteredAt ∧
    tree.returned leaf (invoke operation) enteredAt result returnedAt ∧
    tree.entered leaf (invoke operation) target token enteredAt calledAt ∧
    Observes (fun before operation result after => io.execute (invoke operation) before result after) returnedAt later after

theorem Evaluates.locate (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (id : Nat) (initial : state) (before after : world) (result : value)
    (evaluation : Evaluates io tree machine invoke id initial before result after)
    (target : Target α) (token : Nat) (calledAt : world)
    (entered : Entered io tree machine invoke target token calledAt id initial before) :
    ∃ trace, machine.Executes initial trace result ∧ Located io tree machine invoke initial trace target token before calledAt after := by
  induction evaluation with
  | done returned actual finished =>
    cases entered with
    | here entered =>
      obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke _ _ _ _ returned actual
      have executed := (run.observations io tree invoke _ _ _ _ _ _).1
      rw [finished] at executed
      obtain ⟨β, operation, result, leaf, earlier, later, enteredAt, returnedAt,
        split, invoked, previous, returnedLeaf, enteredLeaf, following⟩ :=
        run.locate_checked io tree invoke _ _ _ _ _ _ _ target token entered
      exact ⟨trace, .done executed, β, operation, result, leaf, earlier, later, enteredAt, returnedAt,
        split, .here invoked, previous, returnedLeaf, enteredLeaf, following⟩
    | next other observed continued rest =>
      obtain ⟨same, _⟩ := tree.unique actual observed
      rw [← same, finished] at continued
      cases continued
  | @next current before middle next result after id returned actual continued rest ih =>
    obtain ⟨firstTrace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke _ _ _ _ returned actual
    obtain ⟨executed, observed⟩ := run.observations io tree invoke _ _ _ _ _ _
    rw [continued] at executed
    cases entered with
    | here entered =>
      obtain ⟨lastTrace, lastExecuted, lastObserved⟩ := rest.observations io tree machine invoke _ _ _ _ _
      obtain ⟨β, operation, result, leaf, earlier, later, enteredAt, returnedAt,
        split, invoked, previous, returnedLeaf, enteredLeaf, following⟩ :=
        run.locate_checked io tree invoke _ _ _ _ _ _ _ target token entered
      refine ⟨firstTrace ++ lastTrace, .next executed lastExecuted,
        β, operation, result, leaf, earlier, later ++ lastTrace, enteredAt, returnedAt,
        ?_, .here invoked, previous, returnedLeaf, enteredLeaf, following.append lastObserved⟩
      simp only [split, List.append_assoc, List.cons_append]
    | next other observedOther continuedOther enteredRest =>
      obtain ⟨same, sameWorld⟩ := tree.unique actual observedOther
      rw [← same, continued] at continuedOther
      cases continuedOther
      cases sameWorld
      obtain ⟨trace, followed, β, operation, result, leaf, earlier, later, enteredAt, returnedAt,
        split, invoked, previous, returnedLeaf, enteredLeaf, following⟩ := ih enteredRest
      refine ⟨firstTrace ++ trace, .next executed followed,
        β, operation, result, leaf, firstTrace ++ earlier, later, enteredAt, returnedAt,
        ?_, .next executed invoked, observed.append previous, returnedLeaf, enteredLeaf, following⟩
      simp only [split, List.append_assoc]

theorem returned_machine_has_native_history (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (native : Boundary io tree) (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (id : Nat) (initial : state) (before after : world)
    (returned : {result // ∃ trace, machine.Executes initial trace result})
    (actual : tree.returned id (machine.interpret invoke initial) before returned after) :
    ∃ trace, machine.Executes initial trace returned.val ∧
      Observes (fun before operation result after => io.execute (invoke operation) before result after) before trace after :=
  (native.returned_unfolds machine invoke id initial before after returned actual).observations io tree machine invoke id initial before after returned.val

theorem returned_machine_locates_entered (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (native : Boundary io tree) (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (id : Nat) (initial : state) (before after calledAt : world)
    (returned : {result // ∃ trace, machine.Executes initial trace result})
    (actual : tree.returned id (machine.interpret invoke initial) before returned after)
    (target : Target α) (token : Nat)
    (entered : tree.entered id (machine.interpret invoke initial) target token before calledAt) :
    ∃ trace, machine.Executes initial trace returned.val ∧
      Located io tree machine invoke initial trace target token before calledAt after :=
  (native.returned_unfolds machine invoke id initial before after returned actual).locate io tree machine invoke id initial before after returned.val
    target token calledAt (native.entered_unfolds machine invoke id initial target token before calledAt entered)

end Process.InvocationLoopSource
