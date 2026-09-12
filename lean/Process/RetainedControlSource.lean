module

public import Process.WorkerReferenceSource
public import Process.PublicationCallerSource
public import Process.RetainedCompletionSource
import all Process.Managed
import all Process.CompletionSource
import all Process.RootCacheSource

public section

namespace Process.RetainedControlSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource Process.LaunchResources
open Process.PublicationCallerSource Process.LocalControlSource

def childControl (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : RootSource names io partialIO owner child)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) source.childAtomic) :
    RetainedChildControl names io owner child.pid (names.child child) (names.stdin child) := by
  have children := ChildPrefixSource.initialized_owner_controls names io source.childIO source.childAtomic
    source.childPartialIO source.childPartial source.childExceptions source.childCatching source.childLocking source.children
    owner child source.childSources source.spawnedAt source.publishedAt source.initialized
  have roots := RootCacheSource.initialized_owner_contents_refine_knowledge names io source.native source.children source.memory partialIO
    source.prefixMemory source.exceptions source.catching owner child.pid (names.child child) (names.stdin child) child rfl rfl
    children.1 source.source source.spawnedAt source.publishedAt source.initialized
  exact {
    native := source.native
    childMemory := source.children
    rootMemory := source.memory
    childIO := source.childIO
    childAtomic := source.childAtomic
    childLocking := source.childLocking
    childCatching := catching
    readable := children.1
    roots := ⟨roots, source.frames⟩
    releasable := children.2
  }

structure AdministrativeControl (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : RootSource names io partialIO owner child) where
  runtime : Machine.LoopBoundary io
  wire : WireResourceFrames.Control io
  lifted : BaseLiftBoundary base io
  tasks : TaskEffects.Boundary base io
  taskFrames : TaskFrameBoundary base
  polling : PollingFrameBoundary base
  childCatching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) roots.childAtomic
  childFrames : CellFrames io roots.children
  rootFrames : CellFrames io roots.memory
  custodyMemory : Memory.Boundary Model.GuardedGroup.State ResourceState io
  custodyFrames : CellFrames io custodyMemory
  releaseMemory : Memory.Boundary Guard.Registration.Registration.ReleaseCache ResourceState io
  releaseFrames : CellFrames io releaseMemory
  abortMemory : Memory.Boundary RegistrationEpoch.AbortCache ResourceState io
  abortFrames : CellFrames io abortMemory
  custodyCatching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custodyMemory.atomic
  custodyCellFrames : owner.CustodyCell (fun cell _ => RefFrames cell io)
  references : (stream : OutputStream) → Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io
  referenceFrames : (stream : OutputStream) → RefFrames (Option (PumpEffects.Worker stream)) io
  target : owner.TargetControl (fun cell _ _ => ∃ memory : Memory.Boundary cell ResourceState io, CellFrames io memory)

theorem birth_publication_local_control
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (files : NativeBoundary io) (allocation : AllocationFrames io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : RootSource names io partialIO owner child)
    (administrative : AdministrativeControl names base io partialIO owner child roots)
    (preparation : LocalPreparationBoundary io owner)
    (publication : LocalPublicationBoundary io memory owner)
    (directories : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex)))
    (before spawnedAt workersAt : ResourceState)
    (birth : owner.BeforeSpawn io child before spawnedAt)
    (published : owner.BeforeWorkers io child spawnedAt workersAt)
    (firstFrames : WorkerReferenceSource.FirstStartFrames base io partialIO scheduler owner child workersAt)
    (workers : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (WorkerReferenceSource.ReferenceSource names base io partialIO administrative.tasks
        (administrative.references stream) owner child log destination workersAt))) :
    ∃ resources, resources.pid = child.pid ∧ resources.identity = names.child child ∧ resources.stdin = names.stdin child ∧
      Nonempty (RetainedLocalControl names base io owner resources) := by
  obtain ⟨directoryLease, directory⟩ := birth_initializes_directory_control io partialIO runtime administrative.runtime files allocation
    owner preparation child directories before spawnedAt birth
  have born := before_spawn_retains_local_descriptors io administrative.runtime files allocation owner preparation child before spawnedAt birth
  have live := before_workers_retains_local_descriptors io memory owner publication child spawnedAt workersAt born published
  obtain ⟨stdoutLease, stderrLease, pumps⟩ := WorkerReferenceSource.initialized_references_refine_ownership names base io
    administrative.lifted partialIO runtime exceptions catching scheduler administrative.tasks administrative.references owner child
    workersAt roots.spawnedAt roots.publishedAt live roots.initialized firstFrames workers
  exact ⟨{
    pid := child.pid
    identity := names.child child
    stdin := names.stdin child
    directory := directoryLease
    stdoutSource := names.handle (PumpEffects.source child .stdout)
    stdoutLog := stdoutLease
    stderrSource := names.handle (PumpEffects.source child .stderr)
    stderrLog := stderrLease
  }, rfl, rfl, rfl, ⟨{
    wire := administrative.wire
    lifted := administrative.lifted
    tasks := administrative.tasks
    taskFrames := administrative.taskFrames
    polling := administrative.polling
    child := childControl names io partialIO owner child roots administrative.childCatching
    childFrames := administrative.childFrames
    rootFrames := administrative.rootFrames
    custodyMemory := administrative.custodyMemory
    custodyFrames := administrative.custodyFrames
    releaseMemory := administrative.releaseMemory
    releaseFrames := administrative.releaseFrames
    abortMemory := administrative.abortMemory
    abortFrames := administrative.abortFrames
    custodyCatching := administrative.custodyCatching
    custodyCellFrames := administrative.custodyCellFrames
    stdoutMemory := administrative.references .stdout
    stderrMemory := administrative.references .stderr
    stdoutFrames := administrative.referenceFrames .stdout
    stderrFrames := administrative.referenceFrames .stderr
    pumps := pumps
    directory := directory
    target := administrative.target
  }⟩⟩

theorem close_checked_refines_retained_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (files : NativeBoundary io) (allocation : AllocationFrames io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : RootSource names io partialIO owner child)
    (administrative : AdministrativeControl names base io partialIO owner child roots)
    (preparation : LocalPreparationBoundary io owner)
    (publication : LocalPublicationBoundary io memory owner)
    (directories : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex)))
    (before spawnedAt workersAt : ResourceState)
    (birth : owner.BeforeSpawn io child before spawnedAt)
    (published : owner.BeforeWorkers io child spawnedAt workersAt)
    (firstFrames : WorkerReferenceSource.FirstStartFrames base io partialIO scheduler owner child workersAt)
    (workers : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (WorkerReferenceSource.ReferenceSource names base io partialIO administrative.tasks
        (administrative.references stream) owner child log destination workersAt)))
    (completionMemory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (completionFrames : CellFrames io completionMemory)
    (completionPartial : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState io completionMemory partialIO)
    (completionExceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) completionMemory.atomic)
    (completionCatching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO)
      completionMemory.atomic completionPartial.atomic completionExceptions)
    (completions : RetainedCompletionSource.WriterSource io completionMemory partialIO completionPartial completionExceptions owner)
    (closeBefore after : ResourceState) (completion : LaunchCompletion)
    (execution : io.execute owner.closeChecked closeBefore (.ok completion) after) :
    after.kernel.rootReaped (names.child child) = true ∧ after.retired (names.stdin child) = true ∧
      ∃ resources, resources.identity = names.child child ∧ RetainedLocalRetired owner resources after := by
  obtain ⟨resources, pid, identity, stdin, control⟩ := birth_publication_local_control names base io partialIO runtime exceptions catching scheduler
    memory files allocation owner child roots administrative preparation publication directories before spawnedAt workersAt birth published firstFrames workers
  obtain ⟨control⟩ := control
  have retired := RetainedCompletionSource.close_checked_refines_local_retirement names base io owner resources control
    completionMemory completionFrames partialIO completionPartial completionExceptions completionCatching completions child
    roots.spawnedAt roots.publishedAt roots.initialized closeBefore after completion execution
  exact ⟨identity ▸ retired.1, stdin ▸ retired.2.1, resources, identity, retired⟩

end Process.RetainedControlSource
