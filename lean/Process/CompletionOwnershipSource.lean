module

public import Process.LocalControlSource
public import Process.CachedReleaseSource
public import Process.ContainmentCallbackSource
import all Process.Managed
import all Process.CompletionSource
import all Process.LocalControlSource
import all Process.Guard.Registration

public section

namespace Process.CompletionOwnershipSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource Process.LaunchResources
open Process.LocalControlSource Process.PublicationCallerSource

structure LocalBasis (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) where
  administrative : LocalControlSource.AdministrativeControl base io
  runtime : Machine.PrefixLoopBoundary io partialIO
  exceptions : ExceptionBoundary IO io
  catching : PrefixCatchBoundary IO io partialIO exceptions
  scheduler : TaskEffects.StartBoundary base io partialIO
  memory : (cell : Type) → Memory.Boundary cell ResourceState io
  references : (cell : Type) → Memory.RefBoundary cell ResourceState io
  files : NativeBoundary io
  allocation : AllocationFrames io
  preparation : ∀ owner, LocalPreparationBoundary io owner
  publication : ∀ owner, LocalPublicationBoundary io memory owner
  childPartialIO : PrefixSemantics IO administrative.childIO
  childPartial : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) administrative.childAtomic
  childExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) administrative.childAtomic
  childCatching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO)
    administrative.childAtomic childPartial childExceptions
  children : ∀ (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig), owner.ChildReleaseControl (fun childCell released closeHandle _ =>
    Nonempty (ChildPrefixSource.NativeControl names io administrative.childIO administrative.childAtomic childPartialIO childPartial
      childExceptions administrative.childLocking (memory _) childCell released closeHandle child))
  directories : ∀ (owner : LaunchCleanupOwner), owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
    Nonempty (DirectorySource io partialIO directory readyName closeDescriptor mutex))

structure LocalNative (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    extends LocalBasis names base io partialIO where
  workers : ∀ owner child stream worker before after,
      WorkerOriginAt base io administrative.tasks references owner child stream worker before after →
      WorkerSource names base io partialIO scheduler administrative.tasks owner child stream worker before after

structure WorkerCallbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (basis : LocalBasis names base io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (stream : OutputStream)
    (worker : PumpEffects.Worker stream) (before after : ResourceState) where
  controls : owner.PumpCell stream (fun log _ => ∀ owned, log ∉ owned →
    Nonempty (ContainmentCallbackSource.Control io partialIO owned owner child))
  native : ContainmentCallbackSource.PumpPrimitives names io
  nativeFrames : ∀ owned, PumpPrefixBoundary io partialIO owned
  administrative : ∀ owned first last, basis.scheduler.administrative first last → ResourceAdvance owned first last
  publication : owner.PumpCell stream (fun _ destination => ∀ owned value first last,
    io.execute (destination.set value) first () last → ResourceAdvance owned first last)
  external : owner.PumpCell stream (fun log destination => ∀ sink endAction contain,
    io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
      ∀ owned, ContainmentCallbackSource.ExternalCallbacks io partialIO owned sink endAction)
  source : owner.PumpCell stream (fun log destination => ∀ sink endAction contain,
    io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
      owner.ContainmentAction (fun action => contain = action))
  transfer : ∀ log sink endAction contain lease task initial startedAt,
    basis.administrative.tasks.origin task (runPump child stream log sink endAction contain) initial →
    initial.descriptors log = some lease →
    basis.administrative.tasks.begins task (runPump child stream log sink endAction contain) initial startedAt →
      startedAt.descriptors log = some lease
  join : ∀ (task : Task (Except IO.Error (Except Managed.Error (PumpEffects.Success stream)))) first last,
    basis.administrative.tasks.finishes task first last → ResourceAdvance [] first last

def LocalBasis.withCallbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (basis : LocalBasis names base io partialIO)
    (callbacks : ∀ owner child stream worker before after,
      WorkerOriginAt base io basis.administrative.tasks basis.references owner child stream worker before after →
        Nonempty (WorkerCallbacks names base io partialIO basis owner child stream worker before after)) :
    LocalNative names base io partialIO := {
  basis with
  workers := by
    intro owner child stream worker before after origin
    obtain ⟨source⟩ := callbacks owner child stream worker before after origin
    exact ContainmentCallbackSource.local_worker_source_from_callbacks names base io partialIO basis.runtime basis.exceptions basis.catching
      basis.scheduler basis.administrative.tasks owner child stream worker before after source.controls source.native source.nativeFrames
      source.administrative source.publication source.external source.source source.transfer source.join
}

structure Context (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (tasks : TaskEffects.Boundary base io) (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (handle : Handle) where
  owner : LaunchCleanupOwner
  child : IO.Process.Child PipedConfig
  registration : Guard.Registration.Registration
  stdout : PumpEffects.Worker .stdout
  stderr : PumpEffects.Worker .stderr
  before : ResourceState
  spawnedAt : ResourceState
  stdoutBefore : ResourceState
  stderrBefore : ResourceState
  completedBefore : ResourceState
  birth : owner.BeforeSpawn io child before spawnedAt
  published : owner.BeforeWorkers io child spawnedAt stdoutBefore
  stdoutOrigin : WorkerOriginAt base io tasks references owner child .stdout stdout stdoutBefore stderrBefore
  stderrOrigin : WorkerOriginAt base io tasks references owner child .stderr stderr stderrBefore completedBefore
  gated : owner.StartupControl (fun directory _ => ∃ (name : String) (ready : ReadyEffects.Accepted directory name child.pid)
    (group : ProcessGuard.ProcessGroupId) (registrar : Guard.Registration.Registrar) (before after : ResourceState),
    GateEffects.Runs io registrar child owner directory name ready group before registration after)
  launched : handle.LaunchedFrom owner registration stdout stderr

theorem launch_has_context (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (tasks : TaskEffects.Boundary base io) (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io) (launcher : Launcher) (handle : Handle)
    (source : LaunchSource base io tasks memory references launcher handle) : Nonempty (Context base io tasks references handle) := by
  obtain ⟨child, name, owner, stdout, stderr, registration, before, spawnedAt, stdoutBefore, stderrBefore, completedBefore,
    spawned, created, birth, published, cells, stdoutOrigin, stderrOrigin, completed, startup, launched⟩ := source
  obtain ⟨startupBefore, startupAfter, readAt, gateBefore, gateAfter, timeout, ready, group, registrar, checked,
    startup, read, positive, gated, rest⟩ := startup
  exact ⟨{
    owner, child, registration, stdout, stderr, before, spawnedAt, stdoutBefore, stderrBefore, completedBefore,
    birth, published, stdoutOrigin, stderrOrigin,
    gated := ⟨name, ready, group, registrar, gateBefore, gateAfter, gated⟩
    launched
  }⟩

theorem context_local_control (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (native : LocalNative names base io partialIO) (handle : Handle)
    (context : Context base io native.administrative.tasks native.references handle) :
    ∃ resources, resources.pid = context.child.pid ∧ resources.identity = names.child context.child ∧
      resources.stdin = names.stdin context.child ∧ Nonempty (ManagedLocalControl names base io handle resources) := by
  obtain ⟨childAt, initialized⟩ := birth_publication_initializes_cells io context.owner context.child context.before context.spawnedAt
    context.stdoutBefore context.birth context.published
  have childControl := launched_child_control names io native.administrative.childIO native.administrative.childAtomic
    native.childPartialIO native.childPartial native.childExceptions native.childCatching native.administrative.childLocking
    (native.memory _) context.owner context.child (native.children context.owner context.child) handle context.registration context.stdout context.stderr
    context.launched context.spawnedAt childAt initialized
  obtain ⟨directoryLease, directory⟩ := launched_directory_control io partialIO native.runtime native.administrative.runtime native.files native.allocation
    context.owner (native.preparation context.owner) context.child (native.directories context.owner) handle context.registration context.stdout context.stderr
    context.launched context.before context.spawnedAt context.birth
  have born := before_spawn_retains_local_descriptors io native.administrative.runtime native.files native.allocation context.owner
    (native.preparation context.owner) context.child context.before context.spawnedAt context.birth
  have live := before_workers_retains_local_descriptors io native.memory context.owner (native.publication context.owner)
    context.child context.spawnedAt context.stdoutBefore born context.published
  obtain ⟨stdoutLease, stderrLease, pumps⟩ := launched_workers_control names base io native.administrative.lifted partialIO native.runtime
    native.exceptions native.catching native.scheduler native.administrative.tasks native.references context.owner context.child context.stdout context.stderr
    context.stdoutBefore context.stderrBefore context.completedBefore live context.stdoutOrigin context.stderrOrigin
    (native.workers _ _ _ _ _ _ context.stdoutOrigin) (native.workers _ _ _ _ _ _ context.stderrOrigin) handle context.registration context.launched
  exact ⟨{
    pid := context.child.pid
    identity := names.child context.child
    stdin := names.stdin context.child
    directory := directoryLease
    stdoutSource := names.handle (PumpEffects.source context.child .stdout)
    stdoutLog := stdoutLease
    stderrSource := names.handle (PumpEffects.source context.child .stderr)
    stderrLog := stderrLease
  }, rfl, rfl, rfl, ⟨{
    runtime := native.administrative.runtime
    catching := native.administrative.catching
    lifted := native.administrative.lifted
    tasks := native.administrative.tasks
    taskFrames := native.administrative.taskFrames
    childIO := native.administrative.childIO
    childAtomic := native.administrative.childAtomic
    childLocking := native.administrative.childLocking
    childCatching := native.administrative.childCatching
    supervisorMemory := native.administrative.supervisorMemory
    supervisorFrames := native.administrative.supervisorFrames
    operationMemory := native.administrative.operationMemory
    operationFrames := native.administrative.operationFrames
    children := childControl
    directory
    pumps
  }⟩⟩

theorem context_allocates_release_cache (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (tasks : TaskEffects.Boundary base io) (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (handle : Handle) (context : Context base io tasks references handle) :
    ∃ allocationBefore initialized, context.registration.ReleaseCell (fun mutex =>
      io.execute (liftM (Std.Mutex.new (none : Guard.Registration.Registration.ReleaseCache))) allocationBefore mutex initialized) := by
  obtain ⟨name, ready, group, registrar, gateBefore, gateAfter, gated⟩ := context.gated
  obtain ⟨_, prepareBefore, prepareAfter, confirmBefore, confirmAfter, tentative, prepared, confirmed⟩ :=
    gate_io_provenance io registrar context.child context.owner _ name ready group gateBefore gateAfter context.registration gated
  obtain ⟨_, _, _, releaseEq, _⟩ := RegistrationEpoch.confirmed_resources tentative context.registration
    (RegistrationEpoch.confirm_preserves_authority io custody tentative context.registration confirmBefore confirmAfter confirmed)
  obtain ⟨_, _, custodyAt, releaseAt, _, _, _, _, _, allocated, _⟩ := RegistrationEpoch.prepare_allocates_before_register
    io catching throwing registrar group prepareBefore prepareAfter tentative prepared
  exact ⟨custodyAt, releaseAt, (releaseEq _).mpr allocated⟩

structure RegistrationSource (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (tasks : TaskEffects.Boundary base (io .client))
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState (io .client))
    (handle : Handle) (context : Context base (io .client) tasks references handle) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary Guard.Registration.Registration.ReleaseCache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  roots : RootSource names (io .client) partialIO context.owner context.child
  operations : OperationSource (io .client) partialIO handle
  scope : ReleaseCacheSource.PublicationScope ResourceState context.registration
  callers : NativeCallers (io .client) partialIO custody prefixCustody context.owner handle operations context.registration scope
  stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache context.registration scope
    (ResourceAdvance [])
  lease : Nat
  requests : CachedReleaseSource.Requests io context.registration (names.child context.child) lease
  covered : ∀ allocationBefore initialized current stored,
    context.registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Guard.Registration.Registration.ReleaseCache))) allocationBefore mutex initialized) →
    context.registration.ReleaseCell (fun mutex => cache.contents mutex current stored) → scope.covers initialized current

theorem context_managed_control (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (native : LocalNative names base (io .client) partialIO) (polling : PollingFrameBoundary base)
    (handle : Handle) (context : Context base (io .client) native.administrative.tasks native.references handle)
    (registration : RegistrationSource names base io partialIO native.administrative.tasks native.references handle context) :
    ∃ (resources : LocalResources) (control : ManagedControl names base (io .client) handle resources),
      resources.pid = context.child.pid ∧ resources.identity = names.child context.child ∧
      resources.stdin = names.stdin context.child ∧ control.pidfdLease = registration.lease := by
  obtain ⟨resources, pid, identity, stdin, ⟨localControl⟩⟩ :=
    context_local_control names base (io .client) partialIO native handle context
  obtain ⟨allocationBefore, initialized, allocated⟩ := context_allocates_release_cache base (io .client)
    native.administrative.tasks native.references native.administrative.catching registration.requests.transport.throwing
    registration.custody handle context
  have invariant := CachedReleaseSource.source_registration_invariant names io partialIO native.administrative.runtime
    registration.custody registration.prefixCustody registration.catching registration.custodyFrames
    registration.cache registration.cacheFrames context.owner context.child registration.roots handle context.registration
    context.stdout context.stderr context.launched registration.operations registration.scope registration.callers
    registration.stores registration.lease registration.requests allocationBefore initialized allocated
    (fun current stored contents => registration.covered allocationBefore initialized current stored allocated contents)
  have controlled : handle.RegistrationControl (fun selected =>
      RegistrationInvariant (io .client) selected resources.identity registration.lease) := by
    dsimp only [Handle.RegistrationControl]
    rw [context.launched.2.2.1, identity]
    exact invariant
  exact ⟨resources, { localControl with pidfdLease := registration.lease, polling, registration := controlled },
    pid, identity, stdin, rfl⟩

def CompletionRetires (io : MonadSemantics IO ResourceState) (handle : Handle)
    (resources : LocalResources) (lease : Nat) : Prop :=
  (∀ before after completion, io.execute handle.awaitChecked before (.ok completion) after →
    ManagedRetired handle resources lease after) ∧
  (∀ before after completion, io.execute handle.tryAwaitChecked before (.ok (some completion)) after →
    ManagedRetired handle resources lease after) ∧
  (∀ before after completion, io.execute handle.terminateChecked before (.ok completion) after →
    ManagedRetired handle resources lease after)

theorem context_completion_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (native : LocalNative names base (io .client) partialIO) (polling : PollingFrameBoundary base)
    (handle : Handle) (context : Context base (io .client) native.administrative.tasks native.references handle)
    (registration : RegistrationSource names base io partialIO native.administrative.tasks native.references handle context) :
    ∃ resources, resources.pid = context.child.pid ∧ resources.identity = names.child context.child ∧
      resources.stdin = names.stdin context.child ∧ CompletionRetires (io .client) handle resources registration.lease := by
  obtain ⟨resources, control, pid, identity, stdin, lease⟩ :=
    context_managed_control names base io partialIO native polling handle context registration
  refine ⟨resources, pid, identity, stdin, ?_, ?_, ?_⟩
  · intro before after completion executed
    rw [← lease]
    exact await_checked_retirement names base (io .client) handle resources control before after completion executed
  · intro before after completion executed
    rw [← lease]
    exact try_await_checked_retirement names base (io .client) handle resources control before after completion executed
  · intro before after completion executed
    rw [← lease]
    exact terminate_checked_retirement names base (io .client) handle resources control before after completion executed

theorem launch_completion_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client))
    (native : LocalNative names base (io .client) partialIO) (polling : PollingFrameBoundary base)
    (throwing : ChannelEpoch.ThrowBoundary (io .client))
    (allocation : ∀ cell, Memory.AllocationBoundary cell ResourceState (io .client) (native.memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell ResourceState (io .client) (native.references cell))
    (launcher : Launcher) (spec : Spec) (launchBefore launchAfter : ResourceState) (handle : Handle)
    (registrations : ∀ context : Context base (io .client) native.administrative.tasks native.references handle,
      Nonempty (RegistrationSource names base io partialIO native.administrative.tasks native.references handle context))
    (execution : (io .client).execute (launcher.launch spec) launchBefore (.ok handle) launchAfter) :
    ∃ resources lease, CompletionRetires (io .client) handle resources lease := by
  have source := launch_success_has_native_origins base (io .client) native.administrative.runtime native.administrative.lifted
    native.administrative.tasks native.administrative.catching throwing native.memory native.references allocation refAllocation
    launcher spec launchBefore launchAfter handle execution
  obtain ⟨context⟩ := launch_has_context base (io .client) native.administrative.tasks native.memory native.references launcher handle source
  obtain ⟨registration⟩ := registrations context
  obtain ⟨resources, _, _, _, retired⟩ := context_completion_retires names base io partialIO native polling handle context registration
  exact ⟨resources, registration.lease, retired⟩

theorem launch_completion_retires_from_callbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (basis : LocalBasis names base (io .client) partialIO)
    (callbacks : ∀ owner child stream worker before after,
      WorkerOriginAt base (io .client) basis.administrative.tasks basis.references owner child stream worker before after →
        Nonempty (WorkerCallbacks names base (io .client) partialIO basis owner child stream worker before after))
    (polling : PollingFrameBoundary base) (throwing : ChannelEpoch.ThrowBoundary (io .client))
    (allocation : ∀ cell, Memory.AllocationBoundary cell ResourceState (io .client) (basis.memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell ResourceState (io .client) (basis.references cell))
    (launcher : Launcher) (spec : Spec) (launchBefore launchAfter : ResourceState) (handle : Handle)
    (registrations : ∀ context : Context base (io .client) basis.administrative.tasks basis.references handle,
      Nonempty (RegistrationSource names base io partialIO basis.administrative.tasks basis.references handle context))
    (execution : (io .client).execute (launcher.launch spec) launchBefore (.ok handle) launchAfter) :
    ∃ resources lease, CompletionRetires (io .client) handle resources lease :=
  launch_completion_retires names base io partialIO (basis.withCallbacks names base (io .client) partialIO callbacks)
    polling throwing allocation refAllocation launcher spec launchBefore launchAfter handle registrations execution

end Process.CompletionOwnershipSource
