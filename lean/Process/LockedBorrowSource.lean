module

public import Process.CustodyBorrowSource
import all Process.Guard.Registration
import all Process.CustodyBorrowSource
import all Process.Effect

public section

namespace Process.LockedBorrowSource

open Process.Effect Process.Model.GuardedGroup Process.Guard.Registration

/-- Native nested-call entry and mutex ownership. `holding mutex acquired current`
means that the acquisition at `acquired` is still active at `current`. The laws
describe atomic primitives; they impose no condition on the stored phase. -/
structure Boundary (io : MonadSemantics IO world) (memory : Memory.Boundary State world io)
    (calls : {α : Type} → IO α → world → world → Prop)
    (holding : Std.Mutex State → world → world → Prop) where
  atomicCalls : {α : Type} → Std.AtomicT State IO α → (world × State) → (world × State) → Prop
  pure_inv : ∀ {α} {value : α} {before current}, ¬ atomicCalls (pure value) before current
  get_inv : ∀ {before current}, ¬ atomicCalls get before current
  bind_inv : ∀ {α β} {action : Std.AtomicT State IO α} {next : α → Std.AtomicT State IO β}
      {before current}, atomicCalls (action >>= next) before current →
    atomicCalls action before current ∨
      ∃ middle returned, memory.atomic.execute action before returned middle ∧
        atomicCalls (next returned) middle current
  lift_inv : ∀ {α} {action : IO α} {before current},
    atomicCalls (liftM action) before current →
      current.2 = before.2 ∧ calls action before.1 current.1
  lock_inv : ∀ {α} {mutex : Std.Mutex State} {action : Std.AtomicT State IO α} {before current},
    calls (mutex.atomically action) before current →
      ∃ acquired initial final,
        memory.enter mutex before acquired ∧ memory.contents mutex acquired initial ∧
        holding mutex acquired current ∧ memory.contents mutex current final ∧
        atomicCalls action (acquired, initial) (current, final)

def BodyCalls (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io)
    (calls : {α : Type} → IO α → world → world → Prop)
    (holding : Std.Mutex State → world → world → Prop)
    (native : Boundary io memory calls holding) (registration : Registration) (action : IO α)
    (before current : world × State) : Prop :=
  native.atomicCalls (Registration.withConfirmedBody registration action) before current

theorem body_entry_has_source_invocation (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io)
    (calls : {α : Type} → IO α → world → world → Prop)
    (holding : Std.Mutex State → world → world → Prop)
    (native : Boundary io memory calls holding) (registration : Registration) (action : IO α)
    (before current : world × State)
    (entered : BodyCalls io memory calls holding native registration action before current) :
    current.2 = before.2 ∧ calls action before.1 current.1 ∧
      ∃ trace, Invokes (CustodyBorrowSource.program registration) trace .action ∧
        Observes (fun first operation result last =>
          memory.atomic.execute (CustodyBorrowSource.invoke action operation) first result last)
          before trace before := by
  rcases native.bind_inv entered with reading | ⟨readAt, state, read, continued⟩
  · exact False.elim (native.get_inv reading)
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst readAt
    subst state
    split at continued
    · exact False.elim (native.pure_inv continued)
    · exact False.elim (native.pure_inv continued)
    · rename_i registered
      rcases native.bind_inv continued with acting | ⟨actedAt, result, acted, returned⟩
      · obtain ⟨sameState, called⟩ := native.lift_inv acting
        refine ⟨sameState, called, [⟨State, .read, before.2⟩], ?_, .cons read .nil⟩
        exact .step (by simp only [registered]; exact .here)
      · exact False.elim (native.pure_inv returned)

theorem with_confirmed_entry_holds_original_cell (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io)
    (calls : {α : Type} → IO α → world → world → Prop)
    (holding : Std.Mutex State → world → world → Prop)
    (native : Boundary io memory calls holding) (registration : Registration) (action : IO α)
    (before current : world)
    (entered : calls (registration.withConfirmedCustody action) before current) :
    ∃ acquired initial trace,
      registration.CustodyCell (fun mutex => memory.enter mutex before acquired ∧
        memory.contents mutex acquired initial ∧ holding mutex acquired current ∧
        memory.contents mutex current initial) ∧
      Invokes (CustodyBorrowSource.program registration) trace .action ∧
      Observes (fun first operation result last =>
        memory.atomic.execute (CustodyBorrowSource.invoke action operation) first result last)
        (acquired, initial) trace (acquired, initial) ∧ calls action acquired current := by
  obtain ⟨acquired, initial, final, locked, contents, active, present, body⟩ := native.lock_inv entered
  obtain ⟨same, called, trace, invoked, observed⟩ :=
    body_entry_has_source_invocation io memory calls holding native registration action _ _ body
  dsimp only at same
  subst final
  exact ⟨acquired, initial, trace, ⟨locked, contents, active, present⟩, invoked, observed, called⟩

end Process.LockedBorrowSource
