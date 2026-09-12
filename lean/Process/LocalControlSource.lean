module

public import Process.StartupResources
public import Process.DirectoryCacheSource
public import Process.ChildPrefixSource
import all Process.Managed
import all Process.CompletionSource
import all Process.LaunchResources
import all Process.DirectoryCacheSource

public section

namespace Process.LocalControlSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource Process.LaunchResources
open ProcessGuard.Posix

structure DirectorySource (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName)) where
  memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io
  prefixMemory : Memory.PrefixBoundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io memory partialIO
  exceptions : ExceptionBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic
  prefixCatch : PrefixCatchBoundary _ memory.atomic prefixMemory.atomic exceptions
  catching : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic
  native : DirectoryCacheSource.NativeFrames io partialIO directory closeDescriptor
  effects : DirectoryBoundary io directory closeDescriptor
  scope : DirectoryCacheSource.SourceScope directory readyName
  source : DirectoryCacheSource.NativeSourceBoundary io partialIO directory readyName closeDescriptor memory prefixMemory exceptions scope
  frames : CellFrames io memory
  covered : ∀ allocationBefore initialized current value,
    io.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
      RuntimeDirectoryEffects.CacheState directory readyName))) allocationBefore mutex initialized →
    memory.contents mutex current value → scope.covers mutex initialized current

theorem birth_initializes_directory_control
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (loops : Machine.LoopBoundary io)
    (files : NativeBoundary io) (allocation : AllocationFrames io) (owner : LaunchCleanupOwner)
    (preparation : LocalPreparationBoundary io owner) (child : IO.Process.Child PipedConfig)
    (native : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex)))
    (before after : ResourceState) (birth : owner.BeforeSpawn io child before after) :
    ∃ lease, owner.RuntimeControl (fun directory readyName closeDescriptor mutex => ∃ memory,
      DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory) := by
  obtain ⟨control⟩ := native
  obtain ⟨allocationBefore, initialized, lease, allocated, owned⟩ :=
    before_spawn_allocates_owned_directory io loops files allocation owner preparation child before after birth
  exact ⟨lease, control.memory, DirectoryCacheSource.control_from_native_source io partialIO runtime loops
    _ _ _ control.memory control.prefixMemory control.exceptions control.prefixCatch control.native lease control.catching
    control.effects control.scope control.source control.frames _ allocationBefore initialized allocated owned
    (fun current value contents => control.covered allocationBefore initialized current value allocated contents)⟩

theorem launched_directory_control
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (loops : Machine.LoopBoundary io)
    (files : NativeBoundary io) (allocation : AllocationFrames io) (owner : LaunchCleanupOwner)
    (preparation : LocalPreparationBoundary io owner) (child : IO.Process.Child PipedConfig)
    (native : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex)))
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (before after : ResourceState) (birth : owner.BeforeSpawn io child before after) :
    ∃ lease, handle.RuntimeControl (fun directory readyName closeDescriptor mutex => ∃ memory,
      DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory) := by
  obtain ⟨lease, control⟩ := birth_initializes_directory_control io partialIO runtime loops files allocation owner preparation
    child native before after birth
  refine ⟨lease, ?_⟩
  dsimp only [Handle.RuntimeControl, LaunchCleanupOwner.RuntimeControl] at control ⊢
  rw [source.2.2.2.2.2.1]
  exact control

theorem launched_child_control (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO Process.ChildRetirement.State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) Process.ChildRetirement.State)
    (partialIO : PrefixSemantics IO childIO)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (locking : Process.ChildRetirement.LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (native : owner.ChildReleaseControl (fun children released closeHandle _ =>
      Nonempty (Process.ChildPrefixSource.NativeControl names io childIO atomic partialIO partialAtomic exceptions locking memory
        children released closeHandle child)))
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (before published : ResourceState) (initialized : owner.InitializedCells io child before published) :
    handle.ChildReleaseControl (fun children released closeHandle _ =>
      Process.ChildRetirement.ControlInvariant names io childIO atomic locking child.pid (names.child child) (names.stdin child)
        children released closeHandle) := by
  have control := (Process.ChildPrefixSource.initialized_owner_controls names io childIO atomic partialIO partialAtomic exceptions
    catching locking memory owner child native before published initialized).2
  dsimp only [Handle.ChildReleaseControl, LaunchCleanupOwner.ChildReleaseControl] at control ⊢
  rw [source.1, source.2.1, source.2.2.2.2.2.2.2.2]
  exact control

theorem birth_publication_initializes_cells (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before spawned workersAt : ResourceState)
    (birth : owner.BeforeSpawn io child before spawned) (published : owner.BeforeWorkers io child spawned workersAt) :
    ∃ childAt, owner.InitializedCells io child spawned childAt := by
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments,
    created, named, environmentRan, allocated, spawnedIO⟩ := birth
  obtain ⟨supervisorAt, targetAt, runtimeAt, stdoutAt, stderrAt, custodyAt, containmentAt, childAllocatedAt, releaseAt, rootAt,
    supervisor, target, runtimeCell, stdout, stderr, custody, containment, childAllocated, release, root, completion⟩ := allocated
  obtain ⟨childAt, retainedAt, retained, childPublished, ownerPublished, targetSet⟩ := published
  exact ⟨childAt, ⟨containmentAt, childAllocatedAt, childAllocated⟩, childPublished,
    ⟨childAllocatedAt, releaseAt, release⟩, ⟨releaseAt, rootAt, root⟩, ⟨rootAt, spawnBefore, completion⟩,
    ⟨targetAt, runtimeAt, runtimeCell⟩, ⟨runtimeAt, stdoutAt, stdout⟩, ⟨stdoutAt, stderrAt, stderr⟩,
    ⟨stderrAt, custodyAt, custody⟩, ⟨environmentAt, supervisorAt, supervisor⟩, ⟨supervisorAt, targetAt, target⟩,
    ⟨custodyAt, containmentAt, containment⟩⟩

def WorkerSource (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (stream : OutputStream)
    (worker : PumpEffects.Worker stream) (before after : ResourceState) : Prop :=
  owner.PumpCell stream (fun log destination => ∀ sink endAction contain lease,
    io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
      Nonempty (WorkerLaunchResources names base io tasks child stream log lease sink endAction contain) ∧
      ∀ owned, log ∉ owned → WorkerStartControl base io partialIO scheduler owned stream sink endAction contain destination)

theorem launched_workers_control (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before between after : ResourceState) (initial : LiveLocalDescriptors owner before)
    (stdoutOrigin : WorkerOriginAt base io tasks references owner child .stdout stdout before between)
    (stderrOrigin : WorkerOriginAt base io tasks references owner child .stderr stderr between after)
    (stdoutNative : WorkerSource names base io partialIO scheduler tasks owner child .stdout stdout before between)
    (stderrNative : WorkerSource names base io partialIO scheduler tasks owner child .stderr stderr between after)
    (handle : Handle) (registration : Guard.Registration.Registration)
    (source : handle.LaunchedFrom owner registration stdout stderr) :
    ∃ stdoutLease stderrLease, handle.PumpWorkers
      (PairedPumpInvariant names base io tasks (names.handle (PumpEffects.source child .stdout)) stdoutLease
        (names.handle (PumpEffects.source child .stderr)) stderrLease) := by
  obtain ⟨stdoutLease, stdoutBound, stdoutActive⟩ := initial.1 owner.resources.stdoutLog (by simp)
  obtain ⟨stderrLease, stderrBound, stderrActive⟩ := initial.1 owner.resources.stderrLog (by simp)
  obtain ⟨stdoutSink, stdoutEnd, stdoutContain, _, _, _, _, stdoutSame, stdoutRan⟩ := stdoutOrigin
  obtain ⟨stderrSink, stderrEnd, stderrContain, _, _, _, _, stderrSame, stderrRan⟩ := stderrOrigin
  obtain ⟨stdoutNative, stdoutStart⟩ := stdoutNative stdoutSink stdoutEnd stdoutContain stdoutLease stdoutRan
  obtain ⟨stderrNative, stderrStart⟩ := stderrNative stderrSink stderrEnd stderrContain stderrLease stderrRan
  obtain ⟨stdoutNative⟩ := stdoutNative
  obtain ⟨stderrNative⟩ := stderrNative
  have firstFrame := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
    [owner.resources.stderrLog] (stdoutStart _ (by simpa using initial.2.2.2)).administrative
    (stdoutStart _ (by simpa using initial.2.2.2)).native child .stdout _ stdoutSink stdoutEnd stdoutContain
    (stdoutStart _ (by simpa using initial.2.2.2)).callbacks (by simpa using initial.2.2.2)
    _ (stdoutStart _ (by simpa using initial.2.2.2)).publication before between stdout stdoutRan
  have stderrBound := (firstFrame.descriptors owner.resources.stderrLog (by simp)).trans stderrBound
  obtain ⟨_, stdoutControl⟩ := start_published_refines_worker_ownership names base io lifted tasks .stdout (references _)
    child _ stdoutLease stdoutSink stdoutEnd stdoutContain stdoutNative _ before between stdout stdoutBound stdoutRan
  obtain ⟨_, stderrControl⟩ := start_published_refines_worker_ownership names base io lifted tasks .stderr (references _)
    child _ stderrLease stderrSink stderrEnd stderrContain stderrNative _ between after stderr stderrBound stderrRan
  obtain ⟨stdoutCustody, stdoutLeaseEq, stdoutSource⟩ := stdoutControl
  obtain ⟨stderrCustody, stderrLeaseEq, stderrSource⟩ := stderrControl
  exact ⟨stdoutLease, stderrLease, launched_handle_owns_workers names base io tasks handle owner registration stdout stderr
    _ stdoutLease _ stderrLease source ⟨stdoutCustody, stderrCustody, stdoutLeaseEq, stderrLeaseEq, stdoutSource, stderrSource⟩⟩

structure AdministrativeControl (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState) where
  runtime : Machine.LoopBoundary io
  catching : CatchBoundary IO io
  lifted : BaseLiftBoundary base io
  tasks : TaskEffects.Boundary base io
  taskFrames : TaskFrameBoundary base
  childIO : MonadSemantics IO ChildRetirement.State
  childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State
  childLocking : ChildRetirement.LockBoundary io childAtomic
  childCatching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic
  supervisorMemory : Memory.Boundary Model.Managed.State ResourceState io
  supervisorFrames : CellFrames io supervisorMemory
  operationMemory : Memory.Boundary OperationState ResourceState io
  operationFrames : CellFrames io operationMemory

theorem launch_source_local_control
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (administrative : AdministrativeControl base io)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (files : NativeBoundary io) (allocation : AllocationFrames io)
    (preparation : ∀ owner, LocalPreparationBoundary io owner)
    (publication : ∀ owner, LocalPublicationBoundary io memory owner)
    (childPartialIO : PrefixSemantics IO administrative.childIO)
    (childPartial : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) administrative.childAtomic)
    (childExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) administrative.childAtomic)
    (childCatching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO)
      administrative.childAtomic childPartial childExceptions)
    (children : ∀ (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig), owner.ChildReleaseControl (fun childCell released closeHandle _ =>
      Nonempty (ChildPrefixSource.NativeControl names io administrative.childIO administrative.childAtomic childPartialIO childPartial
        childExceptions administrative.childLocking (memory _) childCell released closeHandle child)))
    (directories : ∀ (owner : LaunchCleanupOwner), owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex)))
    (workers : ∀ owner child stream worker before after,
      WorkerOriginAt base io administrative.tasks references owner child stream worker before after →
        WorkerSource names base io partialIO scheduler administrative.tasks owner child stream worker before after)
    (launcher : Launcher) (handle : Handle)
    (source : LaunchSource base io administrative.tasks memory references launcher handle) :
    ∃ resources, Nonempty (ManagedLocalControl names base io handle resources) := by
  obtain ⟨child, name, owner, stdout, stderr, registration, coreBefore, spawnedAt, stdoutBefore, stderrBefore, completedBefore,
    spawned, created, birth, published, cells, stdoutOrigin, stderrOrigin, completed, startup, launched⟩ := source
  obtain ⟨childAt, initialized⟩ := birth_publication_initializes_cells io owner child coreBefore spawnedAt stdoutBefore birth published
  have childControl := launched_child_control names io administrative.childIO administrative.childAtomic childPartialIO childPartial
    childExceptions childCatching administrative.childLocking (memory _) owner child (children owner child)
    handle registration stdout stderr launched spawnedAt childAt initialized
  obtain ⟨directoryLease, directoryControl⟩ := launched_directory_control io partialIO runtime administrative.runtime files allocation owner
    (preparation owner) child (directories owner) handle registration stdout stderr launched coreBefore spawnedAt birth
  have born := before_spawn_retains_local_descriptors io administrative.runtime files allocation owner (preparation owner)
    child coreBefore spawnedAt birth
  have workerDescriptors := before_workers_retains_local_descriptors io memory owner (publication owner) child
    spawnedAt stdoutBefore born published
  obtain ⟨stdoutLease, stderrLease, pumpControl⟩ := launched_workers_control names base io administrative.lifted partialIO runtime exceptions catching
    scheduler administrative.tasks references owner child stdout stderr stdoutBefore stderrBefore completedBefore workerDescriptors stdoutOrigin stderrOrigin
    (workers owner child .stdout stdout stdoutBefore stderrBefore stdoutOrigin)
    (workers owner child .stderr stderr stderrBefore completedBefore stderrOrigin) handle registration launched
  exact ⟨{
    pid := child.pid
    identity := names.child child
    stdin := names.stdin child
    directory := directoryLease
    stdoutSource := names.handle (PumpEffects.source child .stdout)
    stdoutLog := stdoutLease
    stderrSource := names.handle (PumpEffects.source child .stderr)
    stderrLog := stderrLease
  }, ⟨{
    runtime := administrative.runtime
    catching := administrative.catching
    lifted := administrative.lifted
    tasks := administrative.tasks
    taskFrames := administrative.taskFrames
    childIO := administrative.childIO
    childAtomic := administrative.childAtomic
    childLocking := administrative.childLocking
    childCatching := administrative.childCatching
    supervisorMemory := administrative.supervisorMemory
    supervisorFrames := administrative.supervisorFrames
    operationMemory := administrative.operationMemory
    operationFrames := administrative.operationFrames
    children := childControl
    directory := directoryControl
    pumps := pumpControl
  }⟩⟩

end Process.LocalControlSource
