module

public import Process.CompletionSource
public import Process.SourceHistory
public import Process.ChildPrefixSource
import all Process.Managed
import all Process.Settlement
import all Process.SourceHistory

public section

namespace Process.RootCacheSource

open Process.Effect Process.Managed Process.Settlement Process.SourceHistory

private theorem empty_knowledge (pid : UInt32) (identity : Nat) (world : ResourceState) :
    RootKnowledgeInvariant pid identity world none := by
  intro observation impossible
  cases impossible

private theorem publish_prefix_knowledge
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (observation : RootEffects.Observation)
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (observed : observation.pid = pid ∧ before.1.kernel.rootReaped identity = true)
    (execution : prefixMemory.atomic.progress (set (some observation)) before after) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  have sameWorld := prefixMemory.set_inv execution
  rcases prefixMemory.set_value execution with unchanged | published
  · simpa only [sameWorld, unchanged] using initial
  · intro actual equal
    rw [published] at equal
    cases equal
    exact ⟨observed.1, sameWorld ▸ observed.2⟩

theorem wait_prefix_preserves_knowledge {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error RootEffects.Observation))
    (sampleRefines : ∀ before after observation, io.execute sample before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (RootEffects.waitCached sample) before after) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, cached, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases cached with
    | some observation => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | none =>
      rcases prefixMemory.atomic.bind_inv continued with sampling | ⟨sampledAt, sampled, sampledIO, continued⟩
      · have retained := prefixMemory.lift_value sampling
        simpa only [retained, ← same] using empty_knowledge pid identity after.1
      · obtain ⟨retained, sampledIO⟩ := memory.lift_inv sampledIO
        have empty : sampledAt.2 = none := retained.trans same.symm
        have known : RootKnowledgeInvariant pid identity sampledAt.1 sampledAt.2 := by
          simpa only [empty] using empty_knowledge pid identity sampledAt.1
        cases sampled with
        | error error => exact prefixMemory.atomic.pure_inv continued ▸ known
        | ok observation =>
          have observed := sampleRefines before.1 sampledAt.1 observation sampledIO
          rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, storedUnit, stored, returned⟩
          · exact publish_prefix_knowledge io memory partialIO prefixMemory pid identity observation
              sampledAt after known observed publishing
          · have storedState := memory.set_inv stored
            have finalState := prefixMemory.atomic.pure_inv returned
            rw [finalState, storedState]
            intro actual equal
            cases equal
            exact observed

theorem poll_prefix_preserves_knowledge {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error (Option RootEffects.Observation)))
    (sampleRefines : ∀ before after observation, io.execute sample before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (RootEffects.pollCached sample) before after) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, cached, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases cached with
    | some observation => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | none =>
      rcases prefixMemory.atomic.bind_inv continued with sampling | ⟨sampledAt, sampled, sampledIO, continued⟩
      · have retained := prefixMemory.lift_value sampling
        simpa only [retained, ← same] using empty_knowledge pid identity after.1
      · obtain ⟨retained, sampledIO⟩ := memory.lift_inv sampledIO
        have empty : sampledAt.2 = none := retained.trans same.symm
        have known : RootKnowledgeInvariant pid identity sampledAt.1 sampledAt.2 := by
          simpa only [empty] using empty_knowledge pid identity sampledAt.1
        cases sampled with
        | error error => exact prefixMemory.atomic.pure_inv continued ▸ known
        | ok sampled =>
          cases sampled with
          | none => exact prefixMemory.atomic.pure_inv continued ▸ known
          | some observation =>
            have observed := sampleRefines before.1 sampledAt.1 observation sampledIO
            rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, storedUnit, stored, returned⟩
            · exact publish_prefix_knowledge io memory partialIO prefixMemory pid identity observation
                sampledAt after known observed publishing
            · have storedState := memory.set_inv stored
              have finalState := prefixMemory.atomic.pure_inv returned
              rw [finalState, storedState]
              intro actual equal
              cases equal
              exact observed

inductive Writer : Type → Type where
  | wait : Writer (Except Error RootEffects.Observation)
  | poll : Writer (Except IO.Error (Option RootEffects.Observation))
  | startup : Writer (Except IO.Error (Option RootEffects.Observation))

def Writer.invoke (wait : IO (Except Error RootEffects.Observation))
    (poll : IO (Except IO.Error (Option RootEffects.Observation)))
    (child : IO.Process.Child PipedConfig) : Writer α → Std.AtomicT (Option RootEffects.Observation) IO α
  | .wait => RootEffects.waitCached wait
  | .poll => RootEffects.pollCached poll
  | .startup => RootEffects.pollCached (RootEffects.pollChecked child)

theorem read_then_lift_preserves_cell
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (action : Option RootEffects.Observation → IO α)
    (before after : ResourceState × Option RootEffects.Observation)
    (execution : prefixMemory.atomic.progress (do (action (← get) : IO α)) before after) :
    after.2 = before.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, cached, read, continued⟩
  · exact congrArg Prod.snd (prefixMemory.get_inv reading)
  · obtain ⟨_, unchanged⟩ := memory.get_inv read
    cases unchanged
    exact prefixMemory.lift_value continued

theorem read_then_pure_preserves_cell
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (result : Option RootEffects.Observation → α)
    (before after : ResourceState × Option RootEffects.Observation)
    (execution : prefixMemory.atomic.progress (do pure (result (← get))) before after) :
    after = before := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, cached, read, continued⟩
  · exact prefixMemory.get_inv reading
  · obtain ⟨_, unchanged⟩ := memory.get_inv read
    cases unchanged
    exact prefixMemory.atomic.pure_inv continued

theorem writer_prefix_preserves_knowledge
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (wait : IO (Except Error RootEffects.Observation))
    (poll : IO (Except IO.Error (Option RootEffects.Observation)))
    (child : IO.Process.Child PipedConfig) (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (waitRefines : ∀ before after observation, io.execute wait before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (pollRefines : ∀ before after observation, io.execute poll before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (operation : Writer α) (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (operation.invoke wait poll child) before after) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  cases operation with
  | wait =>
    exact wait_prefix_preserves_knowledge io memory partialIO prefixMemory pid identity wait
      waitRefines before after initial execution
  | poll =>
    exact poll_prefix_preserves_knowledge io memory partialIO prefixMemory pid identity poll
      pollRefines before after initial execution
  | startup =>
    exact poll_prefix_preserves_knowledge io memory partialIO prefixMemory pid identity (RootEffects.pollChecked child)
      (fun first last observation ran => by
        obtain ⟨pidEq, reaped⟩ := poll_io_refines_reaping names io native child observation first last ran
        exact ⟨pidEq.trans samePid, sameIdentity ▸ reaped⟩) before after initial execution

theorem source_execution_preserves_knowledge
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (pid : UInt32) (identity : Nat) (wait : IO (Except Error RootEffects.Observation))
    (poll : IO (Except IO.Error (Option RootEffects.Observation)))
    (child : IO.Process.Child PipedConfig) (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (waitRefines : ∀ before after observation, io.execute wait before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (pollRefines : ∀ before after observation, io.execute poll before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (history : SourceExecution memory.atomic exceptions prefixMemory.atomic (Writer.invoke wait poll child)
      (ResourceAdvance []) before after) : RootKnowledgeInvariant pid identity after.1 after.2 := by
  have preserves : ∀ {α} (operation : Writer α) first last,
      RootKnowledgeInvariant pid identity first.1 first.2 →
      prefixMemory.atomic.progress (operation.invoke wait poll child) first last →
      RootKnowledgeInvariant pid identity last.1 last.2 :=
    fun operation first last => writer_prefix_preserves_knowledge names io native memory partialIO prefixMemory pid identity
      wait poll child samePid sameIdentity waitRefines pollRefines operation first last
  exact history.preserves memory.atomic exceptions prefixMemory.atomic (Writer.invoke wait poll child)
    (ResourceAdvance []) (RootKnowledgeInvariant pid identity)
    (fun operation first last value known ran => preserves operation first last known (prefixMemory.atomic.returned ran))
    (fun operation first last error known failed => preserves operation first last known (catching.failed failed))
    (fun operation first last known running => preserves operation first last known running)
    (fun first last cached known frame observation equal =>
      ⟨(known observation equal).1, frame.kernel.reaped identity (known observation equal).2⟩)
    before after initial

theorem allocated_contents_refine_knowledge
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (pid : UInt32) (identity : Nat) (wait : IO (Except Error RootEffects.Observation))
    (poll : IO (Except IO.Error (Option RootEffects.Observation)))
    (child : IO.Process.Child PipedConfig) (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (waitRefines : ∀ before after observation, io.execute wait before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (pollRefines : ∀ before after observation, io.execute poll before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (scope : MutexSourceScope (Option RootEffects.Observation) ResourceState Writer (Writer.invoke wait poll child))
    (sources : SourcePrefixBoundary (Option RootEffects.Observation) ResourceState Writer io memory exceptions
      prefixMemory.atomic (Writer.invoke wait poll child) (ResourceAdvance []) scope)
    (mutex : Std.Mutex (Option RootEffects.Observation)) (before initialized current : ResourceState)
    (cached : Option RootEffects.Observation)
    (allocated : io.execute (liftM (Std.Mutex.new none)) before mutex initialized)
    (closedSource : scope.covers mutex initialized current)
    (contents : memory.contents mutex current cached) : RootKnowledgeInvariant pid identity current cached := by
  exact source_execution_preserves_knowledge names io native memory partialIO prefixMemory exceptions catching
    pid identity wait poll child samePid sameIdentity waitRefines pollRefines (initialized, none) (current, cached)
    (empty_knowledge pid identity initialized) (sources.observed allocated closedSource contents)

structure WriterSource (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (wait : IO (Except Error RootEffects.Observation))
    (poll : IO (Except IO.Error (Option RootEffects.Observation)))
    (child : IO.Process.Child PipedConfig) (mutex : Std.Mutex (Option RootEffects.Observation)) where
  scope : MutexSourceScope (Option RootEffects.Observation) ResourceState Writer (Writer.invoke wait poll child)
  native : SourcePrefixBoundary (Option RootEffects.Observation) ResourceState Writer io memory exceptions
    prefixMemory.atomic (Writer.invoke wait poll child) (ResourceAdvance []) scope
  covered : ∀ before initialized current cached,
    io.execute (liftM (Std.Mutex.new none)) before mutex initialized →
    memory.contents mutex current cached → scope.covers mutex initialized current

theorem initialized_owner_contents_refine_knowledge
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child PipedConfig) (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (readable : owner.ChildCell (Process.ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (source : owner.RootProducersControl (fun wait poll => owner.RootControl (fun mutex _ =>
      Nonempty (WriterSource io memory partialIO prefixMemory exceptions wait poll child mutex))))
    (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.RootControl (fun mutex _ => ∀ world cached, memory.contents mutex world cached →
      RootKnowledgeInvariant pid identity world cached) := by
  have producers := Process.CompletionSource.retained_root_producers_refine names io native children
    owner pid identity lease readable
  obtain ⟨writerSource⟩ := source
  obtain ⟨_, _, _, allocated, _⟩ := initialized
  obtain ⟨allocationBefore, allocatedAt, allocated⟩ := allocated
  intro current cached contents
  exact allocated_contents_refine_knowledge names io native memory partialIO prefixMemory exceptions catching
    pid identity _ _ child samePid sameIdentity producers.1 producers.2 writerSource.scope writerSource.native
    _ allocationBefore allocatedAt current cached allocated
    (writerSource.covered allocationBefore allocatedAt current cached allocated contents) contents

theorem initialized_owner_permission_implies_reaped
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child PipedConfig) (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (readable : owner.ChildCell (Process.ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (source : owner.RootProducersControl (fun wait poll => owner.RootControl (fun mutex _ =>
      Nonempty (WriterSource io memory partialIO prefixMemory exceptions wait poll child mutex))))
    (frames : owner.RootControl (fun mutex _ => ∀ first last,
      memory.leave mutex first last → ResourceAdvance [] first last))
    (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.RootCallbacksControl (fun _ ready => ∀ before permittedAt,
      io.execute ready before true permittedAt → permittedAt.kernel.rootReaped identity = true) := by
  have knowledge := initialized_owner_contents_refine_knowledge names io native children memory partialIO prefixMemory
    exceptions catching owner pid identity lease child samePid sameIdentity readable source spawnedAt publishedAt initialized
  exact Process.CompletionSource.retained_root_ready_from_knowledge io memory owner pid identity
    ⟨fun world observation contents => knowledge world (some observation) contents, frames⟩

theorem initialized_permission_from_native_sources
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (childIO : MonadSemantics IO Process.ChildRetirement.State)
    (childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) Process.ChildRetirement.State)
    (childPartialIO : PrefixSemantics IO childIO)
    (childPartial : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic)
    (childExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic)
    (childCatching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO)
      childAtomic childPartial childExceptions)
    (childLocking : Process.ChildRetirement.LockBoundary io childAtomic)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (childSources : owner.ChildReleaseControl (fun childMutex released closeHandle _ =>
      Nonempty (Process.ChildPrefixSource.NativeControl names io childIO childAtomic childPartialIO childPartial
        childExceptions childLocking children childMutex released closeHandle child)))
    (source : owner.RootProducersControl (fun wait poll => owner.RootControl (fun mutex _ =>
      Nonempty (WriterSource io memory partialIO prefixMemory exceptions wait poll child mutex))))
    (frames : owner.RootControl (fun mutex _ => ∀ first last,
      memory.leave mutex first last → ResourceAdvance [] first last))
    (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.RootCallbacksControl (fun _ ready => ∀ before permittedAt,
      io.execute ready before true permittedAt → permittedAt.kernel.rootReaped (names.child child) = true) := by
  have childControl := Process.ChildPrefixSource.initialized_owner_controls names io childIO childAtomic
    childPartialIO childPartial childExceptions childCatching childLocking children owner child childSources
    spawnedAt publishedAt initialized
  exact initialized_owner_permission_implies_reaped names io native children memory partialIO prefixMemory exceptions
    catching owner child.pid (names.child child) (names.stdin child) child rfl rfl childControl.1 source frames
    spawnedAt publishedAt initialized

theorem launched_wait_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (pid : UInt32) (identity lease : Nat)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (readable : owner.ChildCell (Process.ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (knowledge : owner.RootControl (fun mutex _ =>
      (∀ world cached, memory.contents mutex world cached → RootKnowledgeInvariant pid identity world cached) ∧
      (∀ first last, memory.leave mutex first last → ResourceAdvance [] first last)))
    (before after : ResourceState) (observation : RootEffects.Observation)
    (execution : handle.WaitsRoot io before observation after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  have rooted : owner.ObservesRoot io before (.ok observation) after := by
    change io.execute (handle.rootExitObserved.atomically (RootEffects.waitCached (sampleChildExit handle.child)))
      before (.ok observation) after at execution
    rw [source.1, source.2.2.2.2.2.2.2.1] at execution
    exact execution
  exact Process.CompletionSource.retained_root_observation_refines names io native children memory
    owner pid identity lease readable knowledge before after observation rooted

theorem launched_cached_root_refines_reaping
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (pid : UInt32) (identity : Nat)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (knowledge : owner.RootControl (fun mutex _ =>
      (∀ world cached, memory.contents mutex world cached → RootKnowledgeInvariant pid identity world cached) ∧
      (∀ first last, memory.leave mutex first last → ResourceAdvance [] first last)))
    (before after : ResourceState) (observation : RootEffects.Observation)
    (execution : handle.ReadsCachedRoot io before observation after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  unfold Handle.ReadsCachedRoot Handle.cachedRoot at execution
  rw [source.2.2.2.2.2.2.2.1] at execution
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  cases cached with
  | none => cases (io.pure_inv returned).1
  | some root =>
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    cases unchanged
    obtain ⟨first, last, initial, final, _, left, contents, _, ran⟩ := memory.lock_inv read
    obtain ⟨fromCache, unchanged⟩ := memory.get_inv ran
    cases unchanged
    obtain ⟨selected, reaped⟩ := knowledge.1 first initial contents observation fromCache.symm
    exact ⟨selected, (knowledge.2 first after left).kernel.reaped identity reaped⟩

theorem launched_poll_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (pid : UInt32) (identity lease : Nat)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (readable : owner.ChildCell (Process.ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (knowledge : owner.RootControl (fun mutex _ =>
      (∀ world cached, memory.contents mutex world cached → RootKnowledgeInvariant pid identity world cached) ∧
      (∀ first last, memory.leave mutex first last → ResourceAdvance [] first last)))
    (before after : ResourceState) (observation : RootEffects.Observation)
    (execution : handle.PollsRoot io before observation after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  change io.execute (RootEffects.tryPollCached handle.rootExitObserved (sampleChildPoll handle.child))
    before (.ok (some observation)) after at execution
  rw [source.1, source.2.2.2.2.2.2.2.1] at execution
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  cases cached with
  | none => cases (io.pure_inv returned).1
  | some result =>
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    cases unchanged
    obtain ⟨first, last, initial, final, _, left, contents, _, ran⟩ := memory.try_lock_inv read
    have producers := Process.CompletionSource.retained_root_producers_refine names io native children
      owner pid identity lease readable
    have refined := root_poll_cache_refines_knowledge io memory pid identity _ producers.2
      (first, initial) (last, final) (.ok (some observation)) (knowledge.1 first initial contents) ran
    obtain ⟨selected, reaped⟩ := refined.2 observation rfl
    exact ⟨selected, (knowledge.2 last after left).kernel.reaped identity reaped⟩

end Process.RootCacheSource
