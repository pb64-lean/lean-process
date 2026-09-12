module

public import Process.SourceEntry
import all Process.Effect
import all Process.SourceEntry

public section

namespace Process.InvocationTreeSource

open Process.Effect

variable {world : Type} {Target Op : Type → Type} {α β : Type}

/-- Native invocation identities distinguish separate executions of the same IO
action. Bind children retain their actual returned values and call ancestry. -/
structure Boundary (io : MonadSemantics IO world) (Target : Type → Type) where
  returned : {α : Type} → Nat → IO α → world → α → world → Prop
  entered : {α β : Type} → Nat → IO α → Target β → Nat → world → world → Prop
  left : Nat → Nat
  right : Nat → Nat
  observed : ∀ {α} {id action before result after},
    returned (α := α) id action before result after → io.execute action before result after
  unique : ∀ {α} {id action before} {first last : α} {firstAfter lastAfter},
    returned id action before first firstAfter → returned id action before last lastAfter →
      first = last ∧ firstAfter = lastAfter
  bind_returned : ∀ {α β} {id} {action : IO α} {next : α → IO β} {before result after},
    returned id (action >>= next) before result after →
      ∃ middle value, returned (left id) action before value middle ∧
        returned (right id) (next value) middle result after
  pure_never : ∀ {α β} {id} {value : α} {target : Target β} {token before calledAt},
    ¬ entered id (pure value) target token before calledAt
  bind_entered : ∀ {α β γ} {id} {action : IO α} {next : α → IO β} {target : Target γ}
      {token before calledAt},
    entered id (action >>= next) target token before calledAt →
      entered (left id) action target token before calledAt ∨
        ∃ middle value, returned (left id) action before value middle ∧
          entered (right id) (next value) target token middle calledAt

inductive Path (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) :
    Program Op α → Nat → world → List (Event Op) → {β : Type} → Op β → Nat → world → Prop where
  | here {id : Nat} : Path io native invoke (.call operation next) id before [] operation (native.left id) before
  | step {id : Nat} : native.returned (native.left id) (invoke first) before value middle →
      Path io native invoke (next value) (native.right id) middle trace operation leaf enteredAt →
      Path io native invoke (.call first next) id before (⟨_, first, value⟩ :: trace) operation leaf enteredAt

theorem Path.observations (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat) (before : world)
    (trace : List (Event Op)) (operation : Op β) (leaf : Nat) (enteredAt : world)
    (path : Path io native invoke source id before trace operation leaf enteredAt) :
    Invokes source trace operation ∧
      Observes (fun first operation value last => io.execute (invoke operation) first value last) before trace enteredAt := by
  induction path with
  | here => exact ⟨.here, .nil⟩
  | step returned remaining ih => exact ⟨.step ih.1, .cons (native.observed returned) ih.2⟩

/-- Equal-depth source prefixes in one actual invocation share the same child
values and operation. This does not require either invocation to return. -/
theorem Path.equal_depth (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat) (before : world)
    (firstTrace lastTrace : List (Event Op)) (firstOp : Op β) (lastOp : Op γ)
    (firstLeaf lastLeaf : Nat) (firstAt lastAt : world)
    (first : Path io native invoke source id before firstTrace firstOp firstLeaf firstAt)
    (last : Path io native invoke source id before lastTrace lastOp lastLeaf lastAt)
    (depth : firstTrace.length = lastTrace.length) :
    firstTrace = lastTrace ∧ (⟨β, firstOp⟩ : Sigma Op) = ⟨γ, lastOp⟩ ∧ firstLeaf = lastLeaf ∧ firstAt = lastAt := by
  induction first generalizing γ lastTrace lastOp lastLeaf lastAt with
  | here =>
    cases last with
    | here => exact ⟨rfl, rfl, rfl, rfl⟩
    | step returned remaining => simp at depth
  | step returned remaining ih =>
    cases last with
    | here => simp at depth
    | step actual following =>
      obtain ⟨rfl, rfl⟩ := native.unique returned actual
      obtain ⟨sameTrace, sameOp, sameLeaf, sameAt⟩ := ih _ _ _ _ following (by simpa using depth)
      exact ⟨congrArg (List.cons _) sameTrace, sameOp, sameLeaf, sameAt⟩

theorem bare_entered_has_path (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before calledAt : world) (target : Target β) (token : Nat)
    (entered : native.entered id (SourceEntry.interpret invoke source) target token before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (leaf : Nat) (enteredAt : world),
      Path io native invoke source id before trace operation leaf enteredAt ∧
      native.entered leaf (invoke operation) target token enteredAt calledAt := by
  induction source generalizing id before with
  | done => exact False.elim (native.pure_never entered)
  | call operation next ih =>
    rcases native.bind_entered entered with direct | ⟨middle, value, ran, following⟩
    · exact ⟨_, operation, [], native.left id, before, .here, direct⟩
    · obtain ⟨γ, operation, trace, leaf, enteredAt, path, called⟩ := ih value _ _ following
      exact ⟨γ, operation, _ :: trace, leaf, enteredAt, .step ran path, called⟩

private theorem checked_path_from (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source root : Program Op α)
    (certify : ∀ value, (∃ trace, Executes source trace value) → ∃ trace, Executes root trace value)
    (id : Nat) (before calledAt : world) (target : Target β) (token : Nat)
    (entered : native.entered id (Program.interpretFrom invoke root source certify) target token before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (leaf : Nat) (enteredAt : world),
      Path io native invoke source id before trace operation leaf enteredAt ∧
      native.entered leaf (invoke operation) target token enteredAt calledAt := by
  induction source generalizing id before with
  | done => exact False.elim (native.pure_never entered)
  | call operation next ih =>
    rcases native.bind_entered entered with direct | ⟨middle, value, ran, following⟩
    · exact ⟨_, operation, [], native.left id, before, .here, direct⟩
    · obtain ⟨γ, operation, trace, leaf, enteredAt, path, called⟩ := ih value _ _ _ following
      exact ⟨γ, operation, _ :: trace, leaf, enteredAt, .step ran path, called⟩

theorem checked_entered_has_path (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before calledAt : world) (target : Target β) (token : Nat)
    (entered : native.entered id (source.interpret invoke) target token before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (leaf : Nat) (enteredAt : world),
      Path io native invoke source id before trace operation leaf enteredAt ∧
      native.entered leaf (invoke operation) target token enteredAt calledAt :=
  checked_path_from io native invoke source source (fun _ execution => execution) id before calledAt target token entered

inductive Run (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) : Program Op α → Nat → world → List (Event Op) → α → world → Prop where
  | done {id : Nat} : Run io native invoke (.done value) id before [] value before
  | call {id : Nat} : native.returned (native.left id) (invoke operation) before value middle →
      Run io native invoke (next value) (native.right id) middle trace result after →
      Run io native invoke (.call operation next) id before (⟨_, operation, value⟩ :: trace) result after

theorem Run.observations (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before after : world) (trace : List (Event Op)) (result : α)
    (run : Run io native invoke source id before trace result after) :
    Executes source trace result ∧
      Observes (fun before operation value after => io.execute (invoke operation) before value after)
        before trace after := by
  induction run with
  | done => exact ⟨.done, .nil⟩
  | call returned remaining ih => exact ⟨.call ih.1, .cons (native.observed returned) ih.2⟩

theorem Run.unique (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat) (before : world)
    (firstTrace lastTrace : List (Event Op)) (firstValue lastValue : α) (firstAfter lastAfter : world)
    (first : Run io native invoke source id before firstTrace firstValue firstAfter)
    (last : Run io native invoke source id before lastTrace lastValue lastAfter) :
    firstTrace = lastTrace ∧ firstValue = lastValue ∧ firstAfter = lastAfter := by
  induction first generalizing lastTrace lastValue lastAfter with
  | done => cases last; exact ⟨rfl, rfl, rfl⟩
  | call observed rest ih =>
    cases last with
    | call actual following =>
      obtain ⟨rfl, rfl⟩ := native.unique observed actual
      obtain ⟨rfl, rfl, rfl⟩ := ih _ _ _ following
      exact ⟨rfl, rfl, rfl⟩

theorem Path.returned_in_run (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat) (before : world)
    (earlier : List (Event Op)) (operation : Op β) (leaf : Nat) (enteredAt : world)
    (path : Path io native invoke source id before earlier operation leaf enteredAt)
    (trace : List (Event Op)) (result : α) (after : world)
    (run : Run io native invoke source id before trace result after) :
    ∃ (value : β) (returnedAt : world) (later : List (Event Op)),
      trace = earlier ++ ⟨_, operation, value⟩ :: later ∧
      native.returned leaf (invoke operation) enteredAt value returnedAt ∧
      Observes (fun before operation value after => io.execute (invoke operation) before value after)
        returnedAt later after := by
  induction path generalizing trace result after with
  | here =>
    cases run with
    | call returned remaining =>
      exact ⟨_, _, _, rfl, returned, (remaining.observations io native invoke _ _ _ _ _ _).2⟩
  | step returned remaining ih =>
    cases run with
    | call actual following =>
      obtain ⟨rfl, rfl⟩ := native.unique returned actual
      obtain ⟨value, returnedAt, later, exactTrace, actualReturn, suffix⟩ := ih _ _ _ following
      exact ⟨value, returnedAt, later, congrArg (List.cons _) exactTrace, actualReturn, suffix⟩

theorem bare_returned_has_run (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before after : world) (result : α)
    (returned : native.returned id (SourceEntry.interpret invoke source) before result after) :
    ∃ trace, Run io native invoke source id before trace result after := by
  induction source generalizing id before after with
  | done value =>
    obtain ⟨rfl, rfl⟩ := io.pure_inv (native.observed returned)
    exact ⟨[], .done⟩
  | call operation next ih =>
    obtain ⟨middle, value, first, rest⟩ := native.bind_returned returned
    obtain ⟨trace, run⟩ := ih value _ _ _ rest
    exact ⟨_ :: trace, .call first run⟩

private theorem checked_returned_from (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source root : Program Op α)
    (certify : ∀ value, (∃ trace, Executes source trace value) → ∃ trace, Executes root trace value)
    (id : Nat) (before after : world) (result : {value // ∃ trace, Executes root trace value})
    (returned : native.returned id (Program.interpretFrom invoke root source certify) before result after) :
    ∃ trace, Run io native invoke source id before trace result.val after := by
  induction source generalizing id before after with
  | done value =>
    obtain ⟨same, rfl⟩ := io.pure_inv (native.observed returned)
    rw [same]
    exact ⟨[], .done⟩
  | call operation next ih =>
    obtain ⟨middle, value, first, rest⟩ := native.bind_returned returned
    obtain ⟨trace, run⟩ := ih value _ _ _ _ rest
    exact ⟨_ :: trace, .call first run⟩

theorem checked_returned_has_run (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before after : world) (result : {value // ∃ trace, Executes source trace value})
    (returned : native.returned id (source.interpret invoke) before result after) :
    ∃ trace, Run io native invoke source id before trace result.val after :=
  checked_returned_from io native invoke source source (fun _ execution => execution) id before after result returned

def Located (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (trace : List (Event Op))
    (target : Target β) (token : Nat) (before calledAt after : world) : Prop :=
  ∃ (γ : Type) (operation : Op γ) (value : γ) (leaf : Nat)
    (earlier later : List (Event Op)) (enteredAt returnedAt : world),
    trace = earlier ++ ⟨γ, operation, value⟩ :: later ∧
    Invokes source earlier operation ∧
    Observes (fun before operation value after => io.execute (invoke operation) before value after)
      before earlier enteredAt ∧
    native.returned leaf (invoke operation) enteredAt value returnedAt ∧
    native.entered leaf (invoke operation) target token enteredAt calledAt ∧
    Observes (fun before operation value after => io.execute (invoke operation) before value after)
      returnedAt later after

theorem Run.locate_bare (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before after calledAt : world) (trace : List (Event Op)) (result : α)
    (run : Run io native invoke source id before trace result after)
    (target : Target β) (token : Nat)
    (entered : native.entered id (SourceEntry.interpret invoke source) target token before calledAt) :
    Located io native invoke source trace target token before calledAt after := by
  induction run with
  | done => exact False.elim (native.pure_never entered)
  | @call γ operation before value middle next rest result after id first remaining ih =>
    rcases native.bind_entered entered with selected | ⟨otherAt, otherValue, other, selected⟩
    · exact ⟨γ, operation, value, native.left id, [], rest, before, middle,
        rfl, .here, .nil, first, selected, (remaining.observations io native invoke _ _ _ _ _ _).2⟩
    · obtain ⟨rfl, rfl⟩ := native.unique first other
      obtain ⟨δ, selectedOp, selectedValue, leaf, earlier, later, enteredAt, returnedAt,
        exactTrace, invoked, observed, returned, called, suffix⟩ := ih selected
      exact ⟨δ, selectedOp, selectedValue, leaf, _ :: earlier, later, enteredAt, returnedAt,
        congrArg (List.cons _) exactTrace, .step invoked, .cons (native.observed first) observed,
        returned, called, suffix⟩

private theorem checked_locate_from (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source root : Program Op α)
    (certify : ∀ value, (∃ trace, Executes source trace value) → ∃ trace, Executes root trace value)
    (id : Nat) (before after calledAt : world) (trace : List (Event Op)) (result : α)
    (run : Run io native invoke source id before trace result after)
    (target : Target β) (token : Nat)
    (entered : native.entered id (Program.interpretFrom invoke root source certify) target token before calledAt) :
    Located io native invoke source trace target token before calledAt after := by
  induction run with
  | done => exact False.elim (native.pure_never entered)
  | @call γ operation before value middle next rest result after id first remaining ih =>
    rcases native.bind_entered entered with selected | ⟨otherAt, otherValue, other, selected⟩
    · exact ⟨γ, operation, value, native.left id, [], rest, before, middle,
        rfl, .here, .nil, first, selected, (remaining.observations io native invoke _ _ _ _ _ _).2⟩
    · obtain ⟨rfl, rfl⟩ := native.unique first other
      obtain ⟨δ, selectedOp, selectedValue, leaf, earlier, later, enteredAt, returnedAt,
        exactTrace, invoked, observed, returned, called, suffix⟩ := ih _ selected
      exact ⟨δ, selectedOp, selectedValue, leaf, _ :: earlier, later, enteredAt, returnedAt,
        congrArg (List.cons _) exactTrace, .step invoked, .cons (native.observed first) observed,
        returned, called, suffix⟩

theorem Run.locate_checked (io : MonadSemantics IO world) (native : Boundary io Target)
    (invoke : ∀ {β}, Op β → IO β) (source : Program Op α) (id : Nat)
    (before after calledAt : world) (trace : List (Event Op)) (result : α)
    (run : Run io native invoke source id before trace result after)
    (target : Target β) (token : Nat)
    (entered : native.entered id (source.interpret invoke) target token before calledAt) :
    Located io native invoke source trace target token before calledAt after :=
  checked_locate_from io native invoke source source (fun _ execution => execution) id before after calledAt trace result run
    target token entered

end Process.InvocationTreeSource
