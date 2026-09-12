module

public import Process.CompletionSource
public import Process.SourceHistory
import all Process.Managed
import all Process.CompletionSource

public section

namespace Process.RetainedCompletionSource

open Process.Effect Process.Managed Process.CompletionSource Process.Settlement

def Progress (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (owner : LaunchCleanupOwner) (before after : ResourceState × Option LaunchCompletion) : Prop :=
  prefixMemory.atomic.progress owner.closeBody before after

theorem progress_cache_origin (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (owner : LaunchCleanupOwner) (before after : ResourceState × Option LaunchCompletion)
    (completion : LaunchCompletion) (progressed : Progress io memory partialIO prefixMemory owner before after)
    (cached : after.2 = some completion) :
    (before.2 = some completion ∧ after = before) ∨
      ∃ settleBefore, owner.SettlesResources io settleBefore (.ok completion) after.1 := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, previous, read, continued⟩
  · have same := prefixMemory.get_inv reading
    exact .inl ⟨by simpa only [same] using cached, same⟩
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases previous with
    | some previous =>
      have sameWorld := prefixMemory.atomic.pure_inv continued
      exact .inl ⟨by simpa only [sameWorld] using cached, sameWorld⟩
    | none =>
      rcases prefixMemory.atomic.bind_inv continued with idle | ⟨idleAt, ignored, idle, continued⟩
      · have unchanged := prefixMemory.atomic.pure_inv idle
        simp only [unchanged, ← same] at cached
        cases cached
      · obtain ⟨value, unchanged⟩ := memory.atomic.pure_inv idle
        cases unchanged
        cases value
        rcases prefixMemory.atomic.bind_inv continued with starting | ⟨startedAt, ignored, started, continued⟩
        · have kept := prefixMemory.lift_value starting
          simp only [kept, ← same] at cached
          cases cached
        · cases ignored
          have startEmpty : startedAt.2 = none := (memory.lift_inv started).1.trans same.symm
          rcases prefixMemory.atomic.bind_inv continued with reading | ⟨taskAt, task, readTask, continued⟩
          · have kept := prefixMemory.lift_value reading
            simp only [kept, startEmpty] at cached
            cases cached
          · have taskEmpty : taskAt.2 = none := (memory.lift_inv readTask).1.trans startEmpty
            cases task with
            | none =>
              have unchanged := prefixMemory.atomic.pure_inv continued
              simp only [unchanged, taskEmpty] at cached
              cases cached
            | some task =>
              rcases prefixMemory.atomic.bind_inv continued with waiting | ⟨joinedAt, joined, waited, continued⟩
              · have kept := prefixMemory.lift_value waiting
                simp only [kept, taskEmpty] at cached
                cases cached
              · have joinEmpty : joinedAt.2 = none := (memory.lift_inv waited).1.trans taskEmpty
                cases joined with
                | error error =>
                  have unchanged := prefixMemory.atomic.pure_inv continued
                  simp only [unchanged, joinEmpty] at cached
                  cases cached
                | ok ignored =>
                  cases ignored
                  rcases prefixMemory.atomic.bind_inv continued with settling | ⟨settledAt, result, settled, continued⟩
                  · have kept := prefixMemory.lift_value settling
                    simp only [kept, joinEmpty] at cached
                    cases cached
                  · obtain ⟨kept, settled⟩ := memory.lift_inv settled
                    have settledEmpty := kept.trans joinEmpty
                    cases result with
                    | error error =>
                      have unchanged := prefixMemory.atomic.pure_inv continued
                      simp only [unchanged, settledEmpty] at cached
                      cases cached
                    | ok actual =>
                      rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, ignored, stored, returned⟩
                      · have unchanged := prefixMemory.set_inv publishing
                        rcases prefixMemory.set_value publishing with kept | published
                        · simp only [kept, settledEmpty] at cached
                          cases cached
                        · have equal : actual = completion := Option.some.inj (published.symm.trans cached)
                          cases equal
                          exact .inr ⟨joinedAt.1, by simpa only [unchanged, LaunchCleanupOwner.SettlesResources] using settled⟩
                      · have final := (prefixMemory.atomic.pure_inv returned).trans (memory.set_inv stored)
                        have equal : actual = completion := by simpa only [final, Option.some.injEq] using cached
                        cases equal
                        exact .inr ⟨joinedAt.1, by simpa only [final, LaunchCleanupOwner.SettlesResources] using settled⟩

theorem progress_preserves_cache (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (owner : LaunchCleanupOwner) (post : ResourceState → LaunchCompletion → Prop)
    (settles : ∀ before after completion, owner.SettlesResources io before (.ok completion) after → post after completion)
    (before after : ResourceState × Option LaunchCompletion)
    (initial : CompletionCacheInvariant post before.1 before.2)
    (progressed : Progress io memory partialIO prefixMemory owner before after) :
    CompletionCacheInvariant post after.1 after.2 := by
  intro completion cached
  rcases progress_cache_origin io memory partialIO prefixMemory owner before after completion progressed cached with
    ⟨same, unchanged⟩ | ⟨settleBefore, settled⟩
  · exact unchanged ▸ initial completion same
  · exact settles settleBefore after.1 completion settled

inductive Writer : Type → Type where
  | close : Writer (Except Error LaunchCompletion)

def Writer.invoke (owner : LaunchCleanupOwner) : Writer α → Std.AtomicT (Option LaunchCompletion) IO α
  | .close => owner.closeBody

theorem source_execution_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (owner : LaunchCleanupOwner) (post : ResourceState → LaunchCompletion → Prop)
    (settles : ∀ before after completion, owner.SettlesResources io before (.ok completion) after → post after completion)
    (frame : ∀ before after completion, post before completion → ResourceAdvance [] before after → post after completion)
    (before after : ResourceState × Option LaunchCompletion)
    (initial : CompletionCacheInvariant post before.1 before.2)
    (execution : SourceHistory.SourceExecution memory.atomic exceptions prefixMemory.atomic (Writer.invoke owner)
      (ResourceAdvance []) before after) : CompletionCacheInvariant post after.1 after.2 := by
  have progressed : ∀ {α} (writer : Writer α) first last,
      CompletionCacheInvariant post first.1 first.2 → prefixMemory.atomic.progress (writer.invoke owner) first last →
      CompletionCacheInvariant post last.1 last.2 := by
    intro α writer first last known ran
    cases writer
    exact progress_preserves_cache io memory partialIO prefixMemory owner post settles first last known ran
  exact execution.preserves memory.atomic exceptions prefixMemory.atomic (Writer.invoke owner) (ResourceAdvance []) (CompletionCacheInvariant post)
    (fun writer first last result known ran => progressed writer first last known (prefixMemory.atomic.returned ran))
    (fun writer first last error known failed => progressed writer first last known (catching.failed failed))
    progressed (fun first last cache known changed completion cached => frame first last completion (known completion cached) changed)
    before after initial

structure WriterSource (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic) (owner : LaunchCleanupOwner) where
  scope : SourceHistory.MutexSourceScope (Option LaunchCompletion) ResourceState Writer (Writer.invoke owner)
  native : SourceHistory.SourcePrefixBoundary (Option LaunchCompletion) ResourceState Writer io memory exceptions
    prefixMemory.atomic (Writer.invoke owner) (ResourceAdvance []) scope
  covered : owner.CompletionCell (fun mutex => ∀ allocationBefore initialized current value,
    io.execute (liftM (Std.Mutex.new (none : Option LaunchCompletion))) allocationBefore mutex initialized →
    memory.contents mutex current value → scope.covers mutex initialized current)

theorem initialized_cache_refines_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (resources : LocalResources) (control : RetainedLocalControl names base io owner resources)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io) (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (source : WriterSource io memory partialIO prefixMemory exceptions owner)
    (child : IO.Process.Child PipedConfig) (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.CompletionCell (fun mutex => ∀ current value, memory.contents mutex current value →
      CompletionCacheInvariant (fun state _ => RetainedLocalRetired owner resources state) current value) := by
  obtain ⟨_, _, _, _, allocated, _⟩ := initialized
  obtain ⟨before, allocatedAt, allocated⟩ := allocated
  intro current value contents
  exact source_execution_preserves io memory partialIO prefixMemory exceptions catching owner _
    (retained_settlement_local_retirement names base io owner resources control)
    (fun first last _ known changed => known.advance owner resources first last changed)
    (allocatedAt, none) (current, value) (by intro completion impossible; cases impossible)
    (source.native.observed allocated (source.covered before allocatedAt current value allocated contents) contents)

theorem close_checked_refines_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (resources : LocalResources) (control : RetainedLocalControl names base io owner resources)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io) (frames : CellFrames io memory)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (source : WriterSource io memory partialIO prefixMemory exceptions owner)
    (child : IO.Process.Child PipedConfig) (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : io.execute owner.closeChecked before (.ok completion) after) : RetainedLocalRetired owner resources after :=
  retained_close_checked_local_retirement names base io owner resources control memory frames
    (initialized_cache_refines_local_retirement names base io owner resources control memory partialIO prefixMemory exceptions catching
      source child spawnedAt publishedAt initialized) before after completion execution

end Process.RetainedCompletionSource
