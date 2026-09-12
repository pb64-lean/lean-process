module

public import Process.Effect
public import Std.Sync.Mutex

public section

namespace Process.Memory

open Process.Effect

/-- Native reference reads and writes expose only the value of that reference. -/
structure RefBoundary (cell world : Type) (io : MonadSemantics IO world) where
  contents : IO.Ref cell → world → cell → Prop
  get_inv : ∀ {reference : IO.Ref cell} {before after : world} {returned : cell},
    io.execute reference.get before returned after → contents reference after returned
  set_inv : ∀ {reference : IO.Ref cell} {before after : world} {value : cell} {returned : Unit},
    io.execute (reference.set value) before returned after → contents reference after value

/--
Operational meanings of a mutex-protected cell. The atomic state records the
cell value separately from the surrounding world. No property of the stored
value or of a library cleanup action is assumed by these memory laws.
Lock acquisition may wait while other owners change the cell; its contents are
read at the acquired world, not at the original call's world. Entry invariants
and unlock resource frames remain explicit at each use site.
-/
structure Boundary (cell world : Type) (io : MonadSemantics IO world) where
  atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell)
  contents : Std.Mutex cell → world → cell → Prop
  enter : Std.Mutex cell → world → world → Prop
  leave : Std.Mutex cell → world → world → Prop
  get_inv : ∀ {before after : world × cell} {returned : cell},
    atomic.execute get before returned after → returned = before.2 ∧ after = before
  set_inv : ∀ {before after : world × cell} {value : cell} {returned : Unit},
    atomic.execute (set value) before returned after → after = (before.1, value)
  lift_inv : ∀ {value : Type} {action : IO value} {before after : world × cell} {returned : value},
    atomic.execute (liftM action) before returned after →
      after.2 = before.2 ∧ io.execute action before.1 returned after.1
  lock_inv : ∀ {value : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO value}
    {before after : world} {returned : value},
    io.execute (mutex.atomically action) before returned after →
      ∃ lockedBefore lockedAfter initial final,
        enter mutex before lockedBefore ∧ leave mutex lockedAfter after ∧
        contents mutex lockedBefore initial ∧ contents mutex lockedAfter final ∧
        atomic.execute action (lockedBefore, initial) returned (lockedAfter, final)
  try_lock_inv : ∀ {value : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO value}
    {before after : world} {returned : value},
    io.execute (mutex.tryAtomically action) before (some returned) after →
      ∃ lockedBefore lockedAfter initial final,
        enter mutex before lockedBefore ∧ leave mutex lockedAfter after ∧
        contents mutex lockedBefore initial ∧ contents mutex lockedAfter final ∧
        atomic.execute action (lockedBefore, initial) returned (lockedAfter, final)
  try_none_inv : ∀ {value : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO value}
    {before after : world}, io.execute (mutex.tryAtomically action) before none after → after = before

structure PrefixBoundary (cell world : Type) (io : MonadSemantics IO world)
    (memory : Boundary cell world io) (partialIO : PrefixSemantics IO io) where
  atomic : PrefixSemantics (Std.AtomicT cell IO) memory.atomic
  acquiring : Std.Mutex cell → world → world → Prop
  departing : Std.Mutex cell → world → world → Prop
  get_inv : ∀ {before after : world × cell}, atomic.progress get before after → after = before
  set_inv : ∀ {before after : world × cell} {value : cell},
    atomic.progress (set value) before after → after.1 = before.1
  set_value : ∀ {before after : world × cell} {value : cell},
    atomic.progress (set value) before after → after.2 = before.2 ∨ after.2 = value
  lift_inv : ∀ {value : Type} {action : IO value} {before after : world × cell},
    atomic.progress (liftM action) before after → partialIO.progress action before.1 after.1
  lift_value : ∀ {value : Type} {action : IO value} {before after : world × cell},
    atomic.progress (liftM action) before after → after.2 = before.2
  lock_inv : ∀ {value : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO value} {before after : world},
    partialIO.progress (mutex.atomically action) before after → acquiring mutex before after ∨
      ∃ first last initial final, memory.enter mutex before first ∧ memory.contents mutex first initial ∧
        atomic.progress action (first, initial) (last, final) ∧ departing mutex last after
  try_lock_inv : ∀ {value : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO value} {before after : world},
    partialIO.progress (mutex.tryAtomically action) before after → after = before ∨
      ∃ first last initial final, memory.enter mutex before first ∧ memory.contents mutex first initial ∧
        atomic.progress action (first, initial) (last, final) ∧ departing mutex last after

structure AllocationBoundary (cell world : Type) (io : MonadSemantics IO world)
    (memory : Boundary cell world io) : Prop where
  initialized : ∀ {initial : cell} {before after : world} {mutex : Std.Mutex cell},
    io.execute (liftM (Std.Mutex.new initial)) before mutex after → memory.contents mutex after initial
  fresh : ∀ {initial : cell} {before after : world} {mutex : Std.Mutex cell},
    io.execute (liftM (Std.Mutex.new initial)) before mutex after →
      ∀ previous, ¬ memory.contents mutex before previous

structure RefAllocationBoundary (cell world : Type) (io : MonadSemantics IO world)
    (memory : RefBoundary cell world io) : Prop where
  initialized : ∀ {initial : cell} {before after : world} {reference : IO.Ref cell},
    io.execute (liftM (IO.mkRef initial)) before reference after → memory.contents reference after initial
  fresh : ∀ {initial : cell} {before after : world} {reference : IO.Ref cell},
    io.execute (liftM (IO.mkRef initial)) before reference after →
      ∀ previous, ¬ memory.contents reference before previous

/-- Lift physical observations out of the cell component of an atomic execution. -/
theorem observations_project
    {Op : Type → Type} {world cell : Type}
    {before after : world × cell} {trace : List (Event Op)}
    (native : ∀ {α}, world → Op α → α → world → Prop)
    (observed : Observes (fun (before : world × cell) operation result (after : world × cell) =>
      native before.1 operation result after.1) before trace after) :
    Observes native before.1 trace after.1 := by
  induction observed with
  | nil => exact .nil
  | cons observed rest ih => exact .cons observed ih

/-- Serialized completed critical sections and intervening ambient activity. -/
inductive History {cell world value : Type}
    (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (action : Std.AtomicT cell IO value) (frame : cell → world → world → Prop) :
    (world × cell) → (world × cell) → Prop where
  | initial : History atomic action frame state state
  | call : History atomic action frame first before →
      atomic.execute action before returned after → History atomic action frame first after
  | ambient : History atomic action frame first (before, state) → frame state before after →
      History atomic action frame first (after, state)

theorem History.preserves {cell world value : Type}
    {before after : world × cell}
    (atomic : MonadSemantics (Std.AtomicT cell IO) (world × cell))
    (action : Std.AtomicT cell IO value) (frame : cell → world → world → Prop)
    (invariant : world → cell → Prop)
    (callPreserves : ∀ before after returned, invariant before.1 before.2 →
      atomic.execute action before returned after → invariant after.1 after.2)
    (framePreserves : ∀ state before after, invariant before state → frame state before after →
      invariant after state)
    (initial : invariant before.1 before.2) (history : History atomic action frame before after) :
    invariant after.1 after.2 := by
  induction history with
  | initial => exact initial
  | call previous ran ih => exact callPreserves _ _ _ ih ran
  | ambient previous changed ih => exact framePreserves _ _ _ ih changed

end Process.Memory
