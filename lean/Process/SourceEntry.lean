module

public import Process.Effect
import all Process.Effect

public section

namespace Process.SourceEntry

open Process.Effect

def interpret [Monad m] (invoke : ∀ {β}, Op β → m β) : Program Op α → m α
  | .done value => pure value
  | .call operation next => invoke operation >>= fun returned => interpret invoke (next returned)

/-- Direct operation entries within one interpreter activation. Nested leaf
execution does not acquire another operation tag in that activation. -/
structure Boundary (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (Op : Type → Type) (invoke : ∀ {β}, Op β → IO β) where
  calls : {α β : Type} → IO α → Op β → world → world → Prop
  progress : ∀ {α β} {action : IO α} {target : Op β} {before calledAt},
    calls action target before calledAt → partialIO.progress action before calledAt
  pure_inv : ∀ {α β} {value : α} {target : Op β} {before calledAt},
    ¬ calls (pure value) target before calledAt
  bind_inv : ∀ {α β γ} {action : IO α} {next : α → IO β} {target : Op γ} {before calledAt},
    calls (action >>= next) target before calledAt →
      calls action target before calledAt ∨
        ∃ middle returned, io.execute action before returned middle ∧ calls (next returned) target middle calledAt
  operation_inv : ∀ {α β} {operation : Op α} {target : Op β} {before calledAt},
    calls (invoke operation) target before calledAt →
      (⟨β, target⟩ : Sigma Op) = ⟨α, operation⟩ ∧ before = calledAt

theorem entry_has_source_invocation (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    {Op : Type → Type} (invoke : ∀ {β}, Op β → IO β) (boundary : Boundary io partialIO Op invoke)
    (source : Program Op α) (target : Op β) (before calledAt : world)
    (called : boundary.calls (interpret invoke source) target before calledAt) :
    ∃ trace, Invokes source trace target ∧
      Observes (fun {α} first (operation : Op α) returned last =>
        io.execute (invoke operation) first returned last) before trace calledAt := by
  induction source generalizing before calledAt with
  | done value => exact False.elim (boundary.pure_inv called)
  | call operation next ih =>
    rcases boundary.bind_inv called with leaf | ⟨middle, returned, earlier, remaining⟩
    · obtain ⟨same, rfl⟩ := boundary.operation_inv leaf
      obtain ⟨types, values⟩ := Sigma.mk.inj same
      cases types
      cases eq_of_heq values
      exact ⟨[], .here, .nil⟩
    · obtain ⟨trace, invoked, observed⟩ := ih returned middle calledAt remaining
      exact ⟨_ :: trace, .step invoked, .cons earlier observed⟩

private theorem checked_entry_from (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) {Op : Type → Type}
    (invoke : ∀ {β}, Op β → IO β) (boundary : Boundary io partialIO Op invoke)
    (source root : Program Op α)
    (certify : ∀ value, (∃ trace, Executes source trace value) →
      ∃ trace, Executes root trace value)
    (target : Op β) (before calledAt : world)
    (called : boundary.calls (Program.interpretFrom invoke root source certify)
      target before calledAt) :
    ∃ trace, Invokes source trace target ∧
      Observes (fun {α} first (operation : Op α) returned last =>
        io.execute (invoke operation) first returned last) before trace calledAt := by
  induction source generalizing before calledAt with
  | done value => exact False.elim (boundary.pure_inv called)
  | call operation next ih =>
    rcases boundary.bind_inv called with leaf | ⟨middle, returned, earlier, remaining⟩
    · obtain ⟨same, rfl⟩ := boundary.operation_inv leaf
      obtain ⟨types, values⟩ := Sigma.mk.inj same
      cases types
      cases eq_of_heq values
      exact ⟨[], .here, .nil⟩
    · obtain ⟨trace, invoked, observed⟩ := ih returned _ middle calledAt remaining
      exact ⟨_ :: trace, .step invoked, .cons earlier observed⟩

/-- Entering a native operation in the checked interpreter exposes its exact
source invocation and completed prefix, even when that operation never returns. -/
theorem checked_entry_has_source_invocation (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) {Op : Type → Type}
    (invoke : ∀ {β}, Op β → IO β) (boundary : Boundary io partialIO Op invoke)
    (source : Program Op α) (target : Op β) (before calledAt : world)
    (called : boundary.calls (source.interpret invoke) target before calledAt) :
    ∃ trace, Invokes source trace target ∧
      Observes (fun {α} first (operation : Op α) returned last =>
        io.execute (invoke operation) first returned last) before trace calledAt :=
  checked_entry_from io partialIO invoke boundary source source (fun _ execution => execution)
    target before calledAt called

end Process.SourceEntry
