module

public import Process.Memory

@[expose] public section

namespace Process.SourceHistory

open Process.Effect

variable {Op : Type → Type}

/-- A critical section records both returned values and exceptional exits. -/
inductive SectionExit (α : Type) where
  | returned (value : α)
  | failed (error : IO.Error)

structure SourceSection (Op : Type → Type) where
  Result : Type
  operation : Op Result
  exit : SectionExit Result

def SourceSection.Observed (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (entry : SourceSection Op) (before after : world × cell) : Prop :=
  match entry.exit with
  | .returned value => atomic.execute (invoke entry.operation) before value after
  | .failed error => exceptions.fails (invoke entry.operation) before error after

def SourceSection.Returned (entry : SourceSection Op) : Prop :=
  match entry.exit with
  | .returned _ => True
  | .failed _ => False


inductive SourceSections (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop) :
    (world × cell) → List (SourceSection Op) → (world × cell) → Prop where
  | initial : SourceSections atomic exceptions invoke interference state [] state
  | call : SourceSections atomic exceptions invoke interference initial sections before →
      entry.Observed atomic exceptions invoke before after →
      SourceSections atomic exceptions invoke interference initial (sections ++ [entry]) after
  | ambient : SourceSections atomic exceptions invoke interference initial sections (before, value) →
      interference before after →
      SourceSections atomic exceptions invoke interference initial sections (after, value)

/-- Source-use scope enumerates actions, including failed actions, on one
private mutex. It imposes no property on their results or cell updates. -/
structure MutexSourceScope (cell world : Type) (Op : Type → Type)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α) where
  covers : Std.Mutex cell → world → world → Prop

/-- Native acquisition history includes every critical section since allocation.
The separate source scope restricts action provenance, not protocol meaning. -/
structure SourceMutexBoundary (cell world : Type) (Op : Type → Type)
    (io : MonadSemantics IO world) (memory : Memory.Boundary cell world io)
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) memory.atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop)
    (scope : MutexSourceScope cell world Op invoke) where
  journal : Std.Mutex cell → world → List (SourceSection Op) → world → Prop
  contents_unique : ∀ {mutex world left right},
    memory.contents mutex world left → memory.contents mutex world right → left = right
  acquired : ∀ {mutex initial allocationBefore initialized callBefore acquired},
    io.execute (liftM (Std.Mutex.new initial)) allocationBefore mutex initialized →
    scope.covers mutex initialized acquired → memory.enter mutex callBefore acquired →
    ∃ sections current, journal mutex initialized sections acquired ∧ memory.contents mutex acquired current
  ordered : ∀ {mutex first last initial final sections},
    journal mutex first sections last → memory.contents mutex first initial → memory.contents mutex last final →
    SourceSections memory.atomic exceptions invoke interference (first, initial) sections (last, final)
  extended : ∀ {mutex initialized first last unlocked initial final sections entry},
    journal mutex initialized sections first → memory.contents mutex first initial →
    entry.Observed memory.atomic exceptions invoke (first, initial) (last, final) →
    memory.contents mutex last final → memory.leave mutex last unlocked →
    journal mutex initialized (sections ++ [entry]) unlocked ∧ memory.contents mutex unlocked final

/-- Exited critical sections followed by at most one active atomic prefix. -/
inductive SourceExecution (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) atomic)
    (partialAtomic : PrefixSemantics (Std.AtomicT cell IO) atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop) :
    (world × cell) → (world × cell) → Prop where
  | idle : SourceSections atomic exceptions invoke interference initial sections current →
      SourceExecution atomic exceptions partialAtomic invoke interference initial current
  | active : SourceSections atomic exceptions invoke interference initial sections acquired →
      partialAtomic.progress (invoke operation) acquired current →
      SourceExecution atomic exceptions partialAtomic invoke interference initial current

/-- The runtime exposes the active writer as a prefix, never as an exited
critical section. Source-use scope accounts for all writers of the private cell. -/
structure SourcePrefixBoundary (cell world : Type) (Op : Type → Type)
    (io : MonadSemantics IO world) (memory : Memory.Boundary cell world io)
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) memory.atomic)
    (partialAtomic : PrefixSemantics (Std.AtomicT cell IO) memory.atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop)
    (scope : MutexSourceScope cell world Op invoke) : Prop where
  observed : ∀ {mutex initial allocationBefore initialized current value},
    io.execute (liftM (Std.Mutex.new initial)) allocationBefore mutex initialized →
    scope.covers mutex initialized current → memory.contents mutex current value →
    SourceExecution memory.atomic exceptions partialAtomic invoke interference
      (initialized, initial) (current, value)

theorem SourceSections.preserves (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop) (invariant : world → cell → Prop)
    (returned : ∀ {α} (operation : Op α) before after value,
      invariant before.1 before.2 → atomic.execute (invoke operation) before value after →
      invariant after.1 after.2)
    (failed : ∀ {α} (operation : Op α) before after error,
      invariant before.1 before.2 → exceptions.fails (invoke operation) before error after →
      invariant after.1 after.2)
    (ambient : ∀ before after value, invariant before value → interference before after → invariant after value)
    (before after : world × cell) (sections : List (SourceSection Op))
    (history : SourceSections atomic exceptions invoke interference before sections after)
    (initial : invariant before.1 before.2) : invariant after.1 after.2 := by
  induction history with
  | initial => exact initial
  | @call sections before entry after history observed ih =>
    rcases entry with ⟨result, operation, exit⟩
    cases exit with
    | returned value => exact returned operation before after value ih observed
    | failed error => exact failed operation before after error ih observed
  | ambient history changed ih => exact ambient _ _ _ ih changed

theorem SourceExecution.preserves (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (exceptions : ExceptionBoundary (Std.AtomicT cell IO) atomic)
    (partialAtomic : PrefixSemantics (Std.AtomicT cell IO) atomic)
    (invoke : ∀ {α}, Op α → Std.AtomicT cell IO α)
    (interference : world → world → Prop) (invariant : world → cell → Prop)
    (returned : ∀ {α} (operation : Op α) before after value,
      invariant before.1 before.2 → atomic.execute (invoke operation) before value after →
      invariant after.1 after.2)
    (failed : ∀ {α} (operation : Op α) before after error,
      invariant before.1 before.2 → exceptions.fails (invoke operation) before error after →
      invariant after.1 after.2)
    (progressed : ∀ {α} (operation : Op α) before after,
      invariant before.1 before.2 → partialAtomic.progress (invoke operation) before after →
      invariant after.1 after.2)
    (ambient : ∀ before after value, invariant before value → interference before after → invariant after value)
    (before after : world × cell)
    (history : SourceExecution atomic exceptions partialAtomic invoke interference before after)
    (initial : invariant before.1 before.2) : invariant after.1 after.2 := by
  cases history with
  | idle history => exact history.preserves atomic exceptions invoke interference invariant returned failed ambient _ _ _ initial
  | active history running =>
    have acquired := history.preserves atomic exceptions invoke interference invariant returned failed ambient _ _ _ initial
    exact progressed _ _ _ acquired running


end Process.SourceHistory
