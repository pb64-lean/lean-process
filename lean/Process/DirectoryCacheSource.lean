module

public import Process.Settlement
public import Process.SourceHistory
import all Process.Settlement
import all Process.Managed
import all Process.Effect
import all ProcessGuard.Posix

public section

namespace Process.DirectoryCacheSource

open Process.Effect Process.Managed Process.Settlement ProcessGuard.Posix

structure NativeFrames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (directory : Fd) (closeDescriptor : Fd → IO (SysResult Unit)) : Prop where
  unlink : ∀ name, partialIO.Frames (ResourceAdvance [directory]) (Native.unlinkAtRaw directory name 0)
  close : partialIO.Frames (ResourceAdvance []) (closeDescriptor directory)

private theorem unlink_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (directory : Fd)
    (closeDescriptor : Fd → IO (SysResult Unit)) (native : NativeFrames io partialIO directory closeDescriptor)
    (name action : String) : partialIO.Frames (ResourceAdvance [directory]) (UnlinkEffects.checked directory name action) := by
  apply PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans [directory])
  · apply Machine.interpret_frames io partialIO runtime _ (ResourceAdvance.refl [directory])
      (ResourceAdvance.trans [directory])
    intro state
    refine ⟨?_, fun _ => trivial⟩
    intro before after progressed
    change partialIO.progress (unlinkAt directory name) before after at progressed
    unfold unlinkAt at progressed
    split at progressed
    · exact partialIO.pure_inv progressed ▸ ResourceAdvance.refl [directory] before
    · exact native.unlink name before after progressed
  · intro checked
    exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl [directory]) checked.val

private def Keeps (owned : List Fd) (before after : ResourceState × cell) : Prop :=
  after.2 = before.2 ∧ ResourceAdvance owned before.1 after.1

private theorem Keeps.refl (owned : List Fd) (state : ResourceState × cell) : Keeps owned state state :=
  ⟨rfl, ResourceAdvance.refl owned state.1⟩

private theorem Keeps.trans (owned : List Fd) (before middle after : ResourceState × cell)
    (first : Keeps owned before middle) (rest : Keeps owned middle after) : Keeps owned before after :=
  ⟨rest.1.trans first.1, first.2.trans owned _ _ _ rest.2⟩

private theorem lift_keeps (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary cell ResourceState io)
    (prefixMemory : Memory.PrefixBoundary cell ResourceState io memory partialIO)
    (owned : List Fd) (action : IO α) (frame : partialIO.Frames (ResourceAdvance owned) action) :
    prefixMemory.atomic.Frames (Keeps owned) (liftM action) := by
  intro before after progressed
  exact ⟨prefixMemory.lift_value progressed, frame _ _ (prefixMemory.lift_inv progressed)⟩

private theorem pure_keeps (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary cell ResourceState io)
    (prefixMemory : Memory.PrefixBoundary cell ResourceState io memory partialIO)
    (owned : List Fd) (result : α) : prefixMemory.atomic.Frames (Keeps owned) (pure result) :=
  PrefixSemantics.Frames.pure prefixMemory.atomic _ (Keeps.refl owned) result

private theorem remove_prefix_keeps (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (directory : Fd) (readyName : String)
    (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (catching : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions)
    (native : NativeFrames io partialIO directory closeDescriptor) (name action : String) :
    prefixMemory.atomic.Frames (Keeps [directory])
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor (.remove directory name action)) := by
  apply PrefixSemantics.Frames.catching prefixMemory.atomic exceptions catching _ (Keeps.trans [directory])
  · exact lift_keeps io partialIO memory prefixMemory [directory] _
      (unlink_prefix_frame io partialIO runtime directory closeDescriptor native name action)
  · intro error
    exact pure_keeps io partialIO memory prefixMemory [directory] _

private theorem close_prefix_keeps (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (catching : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions)
    (native : NativeFrames io partialIO directory closeDescriptor) :
    prefixMemory.atomic.Frames (Keeps [])
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor (.close directory)) := by
  apply PrefixSemantics.Frames.catching prefixMemory.atomic exceptions catching _ (Keeps.trans [])
  · apply PrefixSemantics.Frames.bind prefixMemory.atomic _ (Keeps.trans [])
    · exact lift_keeps io partialIO memory prefixMemory [] _ native.close
    · intro result
      cases result with
      | error error => exact pure_keeps io partialIO memory prefixMemory [] _
      | ok value => cases value; exact pure_keeps io partialIO memory prefixMemory [] _
  · intro error
    exact pure_keeps io partialIO memory prefixMemory [] _

section

variable (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
  (runtime : Machine.PrefixLoopBoundary io partialIO) (directory : Fd) (readyName : String)
  (closeDescriptor : Fd → IO (SysResult Unit))
  (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
  (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
  (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
  (catching : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions)
  (native : NativeFrames io partialIO directory closeDescriptor)

include partialIO prefixMemory exceptions catching native in
private theorem program_completed_transfers (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (trace : List (Event RuntimeDirectoryEffects.Operation)) (result : Except Error Unit)
    (followed : Executes (RuntimeDirectoryEffects.program directory readyName) trace result)
    (observed : Observes (fun {α} first (operation : RuntimeDirectoryEffects.Operation α) value last =>
      memory.atomic.execute (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor operation) first value last)
      before trace after) : after.2 = .releaseInProgress := by
  cases followed with
  | call first =>
    cases observed with
    | cons removed firstObserved =>
      cases first with
      | call second =>
        cases firstObserved with
        | cons removed secondObserved =>
          cases second with
          | call third =>
            cases secondObserved with
            | cons published thirdObserved =>
              have transferred := memory.set_inv published
              cases third with
              | call done =>
                cases thirdObserved with
                | cons closed lastObserved =>
                  cases done
                  cases lastObserved
                  have kept := close_prefix_keeps io partialIO directory readyName closeDescriptor memory
                    prefixMemory exceptions catching native _ _ (prefixMemory.atomic.returned closed)
                  rw [kept.1, transferred]

include runtime exceptions catching native in
private theorem program_prefix_preserves (lease : Nat)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (initial : before.2 = .owned) (owned : before.1.descriptors directory = some lease)
    (progressed : prefixMemory.atomic.progress
      ((RuntimeDirectoryEffects.program directory readyName).interpret
        (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) before after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 := by
  have cursor := Program.interpret_prefix memory.atomic prefixMemory.atomic
    (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor) _ before after progressed
  cases cursor with
  | completed trace result followed observed =>
    have transferred := program_completed_transfers io partialIO directory readyName closeDescriptor memory
      prefixMemory exceptions catching native before after trace result followed observed
    simp only [transferred, DirectoryCacheInvariant]
  | invoking trace operation atCall followed observed running =>
    cases followed with
    | here =>
      cases observed
      have kept := remove_prefix_keeps io partialIO runtime directory readyName closeDescriptor memory
        prefixMemory exceptions catching native _ _ _ _ running
      rw [kept.1, initial]
      exact (kept.2.descriptors directory (by simp)).trans owned
    | step first =>
      cases observed with
      | cons removed firstObserved =>
        have firstKeep := remove_prefix_keeps io partialIO runtime directory readyName closeDescriptor memory
          prefixMemory exceptions catching native _ _ _ _ (prefixMemory.atomic.returned removed)
        have firstOwned := (firstKeep.2.descriptors directory (by simp)).trans owned
        cases first with
        | here =>
          cases firstObserved
          have kept := remove_prefix_keeps io partialIO runtime directory readyName closeDescriptor memory
            prefixMemory exceptions catching native _ _ _ _ running
          rw [kept.1, firstKeep.1, initial]
          exact (kept.2.descriptors directory (by simp)).trans firstOwned
        | step second =>
          cases firstObserved with
          | cons removed secondObserved =>
            have secondKeep := remove_prefix_keeps io partialIO runtime directory readyName closeDescriptor memory
              prefixMemory exceptions catching native _ _ _ _ (prefixMemory.atomic.returned removed)
            have secondOwned := (secondKeep.2.descriptors directory (by simp)).trans firstOwned
            cases second with
            | here =>
              cases secondObserved
              have unchanged := prefixMemory.set_inv running
              rcases prefixMemory.set_value running with retained | transferred
              · rw [retained, secondKeep.1, firstKeep.1, initial]
                exact unchanged ▸ secondOwned
              · simp only [transferred, DirectoryCacheInvariant]
            | step third =>
              cases secondObserved with
              | cons published thirdObserved =>
                have transferred := memory.set_inv published
                cases third with
                | here =>
                  cases thirdObserved
                  have kept := close_prefix_keeps io partialIO directory readyName closeDescriptor memory
                    prefixMemory exceptions catching native _ _ running
                  rw [kept.1, transferred]
                  trivial
                | step impossible => cases impossible

private theorem publish_result_prefix_preserves (lease : Nat)
    (result : RuntimeDirectoryEffects.Result directory readyName)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (initial : DirectoryCacheInvariant directory lease readyName before.1 before.2)
    (retired : result.value = .ok () → DirectoryRetired lease readyName before.1)
    (progressed : prefixMemory.atomic.progress (do
      set (RuntimeDirectoryEffects.CacheState.released result)
      pure result) before after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv progressed with publishing | ⟨storedAt, ignored, stored, returned⟩
  · have worldSame := prefixMemory.set_inv publishing
    rcases prefixMemory.set_value publishing with kept | changed
    · simpa only [worldSame, kept] using initial
    · simpa only [worldSame, changed, DirectoryCacheInvariant] using retired
  · have same := memory.set_inv stored
    have done := prefixMemory.atomic.pure_inv returned
    rw [done, same]
    exact retired

include runtime exceptions catching native in
theorem cached_prefix_preserves (lease : Nat)
    (loops : Machine.LoopBoundary io)
    (caught : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (effects : DirectoryBoundary io directory closeDescriptor)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (initial : DirectoryCacheInvariant directory lease readyName before.1 before.2)
    (progressed : prefixMemory.atomic.progress (RuntimeDirectoryEffects.cached directory readyName
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) before after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨currentEq, unchanged⟩ := memory.get_inv read
    cases unchanged
    rcases before with ⟨world, state⟩
    dsimp only at currentEq initial continued ⊢
    subst current
    cases state with
    | released result => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | releaseInProgress => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | owned =>
      rcases prefixMemory.atomic.bind_inv continued with executing | ⟨completedAt, completed, executed, publishing⟩
      · exact program_prefix_preserves io partialIO runtime directory readyName closeDescriptor memory
          prefixMemory exceptions catching native lease (world, .owned) after rfl initial executing
      · obtain ⟨trace, followed, observed⟩ := Program.interpret_refines memory.atomic
          (fun first operation value last => memory.atomic.execute
            (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor operation) first value last)
          (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor) (fun ran => ran) _
          (world, .owned) completedAt completed executed
        have transferred := program_completed_transfers io partialIO directory readyName closeDescriptor memory
          prefixMemory exceptions catching native (world, .owned) completedAt trace completed.val followed observed
        have valid : DirectoryCacheInvariant directory lease readyName completedAt.1 completedAt.2 := by
          simp only [transferred, DirectoryCacheInvariant]
        apply publish_result_prefix_preserves io partialIO directory readyName memory prefixMemory lease _
          completedAt after valid ?_ publishing
        intro success
        have physical : Observes (fun first operation value last =>
            DirectoryNativeStep directory first.1 operation value last.1) (world, .owned) trace completedAt := by
          have convert : ∀ first last calls,
              Observes (fun first operation value last => memory.atomic.execute
                (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor operation) first value last)
                first calls last →
              Observes (fun first operation value last => DirectoryNativeStep directory first.1 operation value last.1)
                first calls last := by
            intro first last calls observations
            induction observations with
            | nil => exact .nil
            | cons called rest ih =>
              exact .cons (directory_invoke_refines io loops directory readyName closeDescriptor memory
                caught effects _ _ _ _ called) ih
          exact convert _ _ _ observed
        exact directory_refines_retirement directory lease readyName world completedAt.1 trace initial
          (success ▸ followed) (Memory.observations_project (DirectoryNativeStep directory) physical)

end

inductive History (io : MonadSemantics IO ResourceState) (directory : Fd) (readyName : String)
    (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic) :
    (ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) →
    (ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) → Prop where
  | initial : History io directory readyName closeDescriptor memory exceptions state state
  | returned : History io directory readyName closeDescriptor memory exceptions initial before →
      memory.atomic.execute (RuntimeDirectoryEffects.cached directory readyName
        (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) before result after →
      History io directory readyName closeDescriptor memory exceptions initial after
  | failed : History io directory readyName closeDescriptor memory exceptions initial before →
      exceptions.fails (RuntimeDirectoryEffects.cached directory readyName
        (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) before error after →
      History io directory readyName closeDescriptor memory exceptions initial after
  | ambient : History io directory readyName closeDescriptor memory exceptions initial (before, value) →
      DirectoryCacheFrame directory readyName value before after →
      History io directory readyName closeDescriptor memory exceptions initial (after, value)

inductive Execution (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic) :
    (ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) →
    (ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) → Prop where
  | idle : History io directory readyName closeDescriptor memory exceptions initial current →
      Execution io partialIO directory readyName closeDescriptor memory prefixMemory exceptions initial current
  | active : History io directory readyName closeDescriptor memory exceptions initial acquired →
      prefixMemory.atomic.progress (RuntimeDirectoryEffects.cached directory readyName
        (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) acquired current →
      Execution io partialIO directory readyName closeDescriptor memory prefixMemory exceptions initial current

theorem source_execution_preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (loops : Machine.LoopBoundary io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (catching : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions)
    (native : NativeFrames io partialIO directory closeDescriptor) (lease : Nat)
    (caught : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (effects : DirectoryBoundary io directory closeDescriptor)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (initial : DirectoryCacheInvariant directory lease readyName before.1 before.2)
    (execution : Execution io partialIO directory readyName closeDescriptor memory prefixMemory exceptions before after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 := by
  have exited : ∀ first last,
      History io directory readyName closeDescriptor memory exceptions first last →
      DirectoryCacheInvariant directory lease readyName first.1 first.2 →
      DirectoryCacheInvariant directory lease readyName last.1 last.2 := by
    intro first last history valid
    induction history with
    | initial => exact valid
    | returned previous ran ih =>
      exact cached_prefix_preserves io partialIO runtime directory readyName closeDescriptor memory prefixMemory
        exceptions catching native lease loops caught effects _ _ ih (prefixMemory.atomic.returned ran)
    | failed previous raised ih =>
      exact cached_prefix_preserves io partialIO runtime directory readyName closeDescriptor memory prefixMemory
        exceptions catching native lease loops caught effects _ _ ih (catching.failed raised)
    | ambient previous frame ih =>
      exact ih.advance directory lease readyName _ _ _ frame
  cases execution with
  | idle history => exact exited before after history initial
  | active history running =>
    exact cached_prefix_preserves io partialIO runtime directory readyName closeDescriptor memory prefixMemory
      exceptions catching native lease loops caught effects _ _ (exited _ _ history initial) running

structure SourceScope (directory : Fd) (readyName : String) where
  covers : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName) → ResourceState → ResourceState → Prop

/-- Native history accounts for every writer of the private cell, including an
active writer and failed calls. Ambient steps retain the currently owned leases. -/
structure NativeSourceBoundary (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (scope : SourceScope directory readyName) : Prop where
  observed : ∀ mutex allocationBefore initialized current value,
    io.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
      RuntimeDirectoryEffects.CacheState directory readyName))) allocationBefore mutex initialized →
    scope.covers mutex initialized current → memory.contents mutex current value →
    Execution io partialIO directory readyName closeDescriptor memory prefixMemory exceptions
      (initialized, .owned) (current, value)

theorem control_from_native_source (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (loops : Machine.LoopBoundary io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (catching : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions)
    (native : NativeFrames io partialIO directory closeDescriptor) (lease : Nat)
    (caught : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (effects : DirectoryBoundary io directory closeDescriptor) (scope : SourceScope directory readyName)
    (source : NativeSourceBoundary io partialIO directory readyName closeDescriptor memory prefixMemory exceptions scope)
    (frames : CellFrames io memory)
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName))
    (allocationBefore initialized : ResourceState)
    (allocated : io.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
      RuntimeDirectoryEffects.CacheState directory readyName))) allocationBefore mutex initialized)
    (owned : initialized.descriptors directory = some lease)
    (covered : ∀ current value, memory.contents mutex current value → scope.covers mutex initialized current) :
    DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory := {
  native := effects
  catching := caught
  owned := fun current value contents => source_execution_preserves io partialIO runtime loops directory readyName
    closeDescriptor memory prefixMemory exceptions catching native lease caught effects (initialized, .owned)
    (current, value) owned (source.observed mutex allocationBefore initialized current value allocated (covered _ _ contents) contents)
  enter := frames.enter mutex
  unlock := frames.leave mutex
}

end Process.DirectoryCacheSource
