module

public import Process.Settlement
import all Process.Memory
import all Process.Effect

public section

namespace Process.MemoryResources

open Process.Effect Process.Settlement ProcessGuard.Posix

abbrev WorldAdvance (owned : List Fd) (before after : ResourceState × cell) : Prop :=
  ResourceAdvance owned before.1 after.1

structure MutexPrefixFrames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary cell ResourceState io)
    (prefixMemory : Memory.PrefixBoundary cell ResourceState io memory partialIO) (owned : List Fd) : Prop where
  acquiring : ∀ mutex before after, prefixMemory.acquiring mutex before after → ResourceAdvance owned before after
  enter : ∀ mutex before after, memory.enter mutex before after → ResourceAdvance owned before after
  departing : ∀ mutex before after, prefixMemory.departing mutex before after → ResourceAdvance owned before after

structure PrefixControl (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (cell : Type) (owned : List Fd) where
  memory : Memory.Boundary cell ResourceState io
  prefixMemory : Memory.PrefixBoundary cell ResourceState io memory partialIO
  mutexFrames : MutexPrefixFrames io partialIO memory prefixMemory owned

theorem PrefixControl.pure_frame (control : PrefixControl io partialIO cell owned) (value : α) :
    control.prefixMemory.atomic.Frames (WorldAdvance owned) (pure value) := by
  intro before after execution
  have same := congrArg Prod.fst (control.prefixMemory.atomic.pure_inv execution)
  change ResourceAdvance owned before.1 after.1
  exact same ▸ ResourceAdvance.refl owned before.1

theorem PrefixControl.get_frame (control : PrefixControl io partialIO cell owned) :
    control.prefixMemory.atomic.Frames (WorldAdvance owned) get := by
  intro before after execution
  have same := congrArg Prod.fst (control.prefixMemory.get_inv execution)
  change ResourceAdvance owned before.1 after.1
  exact same ▸ ResourceAdvance.refl owned before.1

theorem PrefixControl.set_frame (control : PrefixControl io partialIO cell owned) (value : cell) :
    control.prefixMemory.atomic.Frames (WorldAdvance owned) (set value) := by
  intro before after execution
  change ResourceAdvance owned before.1 after.1
  exact control.prefixMemory.set_inv execution ▸ ResourceAdvance.refl owned before.1

theorem PrefixControl.lift_frame (control : PrefixControl io partialIO cell owned) (action : IO α)
    (frame : partialIO.Frames (ResourceAdvance owned) action) :
    control.prefixMemory.atomic.Frames (WorldAdvance owned) (liftM action) := by
  intro before after execution
  exact frame before.1 after.1 (control.prefixMemory.lift_inv execution)

theorem PrefixControl.bind_frame (control : PrefixControl io partialIO cell owned)
    (action : Std.AtomicT cell IO α) (next : α → Std.AtomicT cell IO β)
    (frame : control.prefixMemory.atomic.Frames (WorldAdvance owned) action)
    (continued : ∀ value, control.prefixMemory.atomic.Frames (WorldAdvance owned) (next value)) :
    control.prefixMemory.atomic.Frames (WorldAdvance owned) (action >>= next) :=
  PrefixSemantics.Frames.bind control.prefixMemory.atomic _
    (fun _ _ _ first rest => first.trans owned _ _ _ rest) action next frame continued

theorem PrefixControl.lock_frame (control : PrefixControl io partialIO cell owned)
    (mutex : Std.Mutex cell) (action : Std.AtomicT cell IO α)
    (frame : control.prefixMemory.atomic.Frames (WorldAdvance owned) action) :
    partialIO.Frames (ResourceAdvance owned) (mutex.atomically action) := by
  intro before after execution
  rcases control.prefixMemory.lock_inv execution with waiting | ⟨first, last, initial, final, entered, contents, body, departed⟩
  · exact control.mutexFrames.acquiring _ _ _ waiting
  · exact (control.mutexFrames.enter mutex before first entered).trans owned _ _ _
      ((frame (first, initial) (last, final) body).trans owned _ _ _
        (control.mutexFrames.departing mutex last after departed))

theorem PrefixControl.try_lock_frame (control : PrefixControl io partialIO cell owned)
    (mutex : Std.Mutex cell) (action : Std.AtomicT cell IO α)
    (frame : control.prefixMemory.atomic.Frames (WorldAdvance owned) action) :
    partialIO.Frames (ResourceAdvance owned) (mutex.tryAtomically action) := by
  intro before after execution
  rcases control.prefixMemory.try_lock_inv execution with unavailable | ⟨first, last, initial, final, entered, contents, body, departed⟩
  · exact unavailable ▸ ResourceAdvance.refl owned before
  · exact (control.mutexFrames.enter mutex before first entered).trans owned _ _ _
      ((frame (first, initial) (last, final) body).trans owned _ _ _
        (control.mutexFrames.departing mutex last after departed))

end Process.MemoryResources
