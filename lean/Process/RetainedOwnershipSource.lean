module

public import Process.RetainedCustodySource
public import Process.RetainedReleaseSource
public import Process.AbortRetirementSource
public import Process.ContainmentCallbackSource
import all Process.Managed
import all Process.CompletionSource
import all Process.RetainedCompletionSource
import all Process.RetainedCustodySource
import all Process.Guard.Registration
import all Process.RegistrationEpoch

public section

namespace Process.RetainedOwnershipSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource
open Process.Guard.Registration Process.RetainedCustodySource
open Process.LaunchResources

structure PreGateSource (names : ResourceNames) (parent : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) where
  childIO : MonadSemantics IO ResourceState
  partialChild : PrefixSemantics IO childIO
  view : ChildHostOwnership.HostView ResourceState
  kernel : view.kernel = ResourceState.kernel
  spawn : NativeHostSpawn names parent view
  memory : Memory.Boundary Model.GuardedGroup.State ResourceState parent
  holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop
  name : String
  ordered : ResourceState → ResourceState → Prop
  timeline : GatePipeSource.Timeline parent ordered
  pipe : GatePipeSource.NativePipe parent childIO child ordered
  writers : GatePipeSource.NativeWriters parent childIO memory holding child owner name ordered pipe
  custody : NativeHistory parent owner child ordered
  covered : ∀ allocationBefore initialized current, Allocated parent owner allocationBefore initialized →
    custody.scope.covers initialized current
  native : ChildHostOwnership.NativeFrames childIO partialChild (view.PreservesUnstarted (names.child child))
  processRuntime : NativeHostRuntime view (names.child child)
  membership : ChildHostOwnership.NativeGroupMembership view (names.child child)
  isolation : ChildHostOwnership.GroupIsolation view (names.child child)
  runtime : Machine.PrefixLoopBoundary childIO partialChild
  exceptions : ExceptionBoundary IO childIO
  catching : PrefixCatchBoundary IO childIO partialChild exceptions
  loops : Machine.LoopBoundary childIO
  connected : ∀ arguments before born after, spawn.created arguments before child born after → pipe.connected born
  host : ∀ arguments before born after, spawn.created arguments before child born after →
    ∀ current, current.kernel.rootReaped (names.child child) = true →
      ∃ (options : ProcessGuard.ChildHostOptions) (entered exited : ResourceState),
        processRuntime.administrative born entered ∧
        partialChild.progress (ProcessGuard.runChildHost options) entered exited ∧
        processRuntime.administrative exited current
  lifetime : ∀ arguments before born after, spawn.created arguments before child born after →
    ∀ current, current.kernel.rootReaped (names.child child) = true → ∀ readBefore readAfter bytes,
      childIO.execute (ProcessGuard.Posix.Native.readRaw 0 1) readBefore (.ok bytes) readAfter →
        ordered born readBefore ∧ ordered readBefore current

theorem PreGateSource.read_scope (names : ResourceNames) (parent : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : PreGateSource names parent owner child) (before after : ResourceState)
    (birth : owner.BeforeSpawn parent child before after) (current : ResourceState) :
    ReadScope parent owner child source.ordered source.custody current := by
  obtain ⟨allocationBefore, initialized, allocated⟩ := before_spawn_allocates_custody parent owner child before after birth
  exact ⟨allocationBefore, initialized, allocated, source.covered allocationBefore initialized current allocated⟩

theorem PreGateSource.absent (names : ResourceNames) (parent : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : PreGateSource names parent owner child) (birthBefore birthAfter : ResourceState)
    (birth : owner.BeforeSpawn parent child birthBefore birthAfter)
    (value : Value) (before after : ResourceState) (read : value.Reads parent owner before after)
    (preGate : value.IsPreGate) (reaped : before.kernel.rootReaped (names.child child) = true) :
    before.kernel.groupAlive (names.child child) = false := by
  have scopeKnown := source.read_scope names parent owner child birthBefore birthAfter birth before
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments, _, _, _, _, spawned⟩ := birth
  obtain ⟨born, created⟩ := source.spawn.creation arguments spawnBefore child birthAfter spawned
  obtain ⟨options, hostBefore, hostAfter, entered, host, exited⟩ := source.host arguments spawnBefore born birthAfter created before reaped
  exact isolated_pre_gate_reaped_group_absent names parent source.childIO source.partialChild source.view source.kernel
    source.spawn source.memory source.holding child owner source.name source.ordered source.timeline source.pipe source.writers
    source.custody source.native source.processRuntime source.membership source.isolation source.runtime source.exceptions source.catching source.loops
    arguments spawnBefore birthAfter born spawned created (source.connected arguments spawnBefore born birthAfter created)
    value before after before read preGate scopeKnown
    (source.lifetime arguments spawnBefore born birthAfter created before reaped) options hostBefore hostAfter entered host exited reaped

structure ReleaseSource (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child)
    (registration : Registration) (lease : Nat) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary Registration.ReleaseCache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  scope : ReleaseCacheSource.PublicationScope ResourceState registration
  callers : RetainedReleaseSource.NativeCallers (io .client) partialIO custody prefixCustody owner registration scope
  stores : ReleaseCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance [])
  requests : CachedReleaseSource.Requests io registration (names.child child) lease
  covered : ∀ allocationBefore initialized current stored,
    registration.ReleaseCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized) →
    registration.ReleaseCell (fun mutex => cache.contents mutex current stored) → scope.covers initialized current

structure AbortSource (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (child : IO.Process.Child PipedConfig)
    (registration : TentativeRegistration) (lease : Nat) where
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client)
  prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState (io .client) custody partialIO
  custodyFrames : CellFrames (io .client) custody
  cache : Memory.Boundary AbortCacheSource.Cache ResourceState (io .client)
  cacheFrames : CellFrames (io .client) cache
  scope : AbortCacheSource.PublicationScope ResourceState registration
  stores : AbortCacheSource.NativeStoreOrigin (io .client) partialIO custody prefixCustody cache registration scope (ResourceAdvance [])
  requests : AbortRetirementSource.Requests io registration (names.child child) lease
  covered : ∀ allocationBefore initialized current stored,
    registration.AbortCell (fun mutex => (io .client).execute
      (liftM (Std.Mutex.new (none : AbortCacheSource.Cache))) allocationBefore mutex initialized) →
    registration.AbortCell (fun mutex => cache.contents mutex current (some stored)) → scope.covers initialized current

structure CustodySource (names : ResourceNames) (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO (io .client)) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : ProcessGuard.RegistrationToken → Nat) where
  roots : PublicationCallerSource.RootSource names (io .client) partialIO owner child
  preGate : PreGateSource names (io .client) owner child
  release : ∀ registration before after, owner.ReadsGuardedCustody (io .client) registration before after →
    Nonempty (ReleaseSource names io partialIO owner child roots registration (leases registration.token))
  abort : ∀ registration before after, owner.ReadsTentativeCustody (io .client) registration before after →
    Nonempty (AbortSource names io partialIO child registration (leases registration.token))

def ReceiptRetired (leases : ProcessGuard.RegistrationToken → Nat) (state : ResourceState) : LaunchCustodyReceipt → Prop
  | .unregistered => True
  | .aborted _ token _ _ | .released _ token _ _ _ => state.kernel.leaseRetired (leases token) = true

theorem ReceiptRetired.advance (leases : ProcessGuard.RegistrationToken → Nat) (receipt : LaunchCustodyReceipt)
    (before after : ResourceState) (retired : ReceiptRetired leases before receipt) (frame : ResourceAdvance [] before after) :
    ReceiptRetired leases after receipt := by
  cases receipt with
  | unregistered => trivial
  | aborted group token registered receipt => exact frame.kernel.retired (leases token) retired
  | released group token registered confirmed receipt => exact frame.kernel.retired (leases token) retired

theorem custody_settlement_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (resources : LocalResources)
    (localControl : RetainedLocalControl names base (io .client) owner resources)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (birthBefore birthAfter : ResourceState) (birth : owner.BeforeSpawn (io .client) child birthBefore birthAfter)
    (before after : ResourceState) (receipt : LaunchCustodyReceipt)
    (reaped : before.kernel.rootReaped (names.child child) = true)
    (execution : owner.SettlesCustody (io .client) before (.ok receipt) after) :
    after.kernel.groupAlive (names.child child) = false ∧ ReceiptRetired leases after receipt := by
  have frame := localControl.custody_frame names base (io .client) owner resources before after receipt execution
  have observed := settled_receipt_has_source (io .client) owner before after receipt execution
  cases observed with
  | unregistered read =>
    have absent := source.preGate.absent names (io .client) owner child birthBefore birthAfter birth .local before after read trivial reaped
    exact ⟨frame.kernel.absent _ reaped absent, trivial⟩
  | released registration readAt terminatedAt receipt read terminated released =>
    obtain ⟨native⟩ := source.release registration before readAt read
    obtain ⟨allocationBefore, initialized, allocated⟩ := guarded_read_allocates_release_cache (io .client)
      native.requests.transport.catching native.requests.transport.throwing native.custody owner child source.preGate.ordered
      source.preGate.custody registration before readAt read
      (source.preGate.read_scope names (io .client) owner child birthBefore birthAfter birth before)
    have invariant := RetainedReleaseSource.source_registration_invariant names io partialIO localControl.wire.runtime
      native.custody native.prefixCustody native.catching native.custodyFrames native.cache native.cacheFrames owner child
      source.roots registration native.scope native.callers native.stores (leases registration.token) native.requests
      allocationBefore initialized allocated (fun current stored contents => native.covered allocationBefore initialized current stored allocated contents)
    obtain ⟨custody, cache, custodyFrames, cacheFrames, cached⟩ := invariant
    have retired := (RegistrationEpoch.release_receipt_refines_retirement (io .client) custody custodyFrames cache cacheFrames
      registration (names.child child) (leases registration.token) cached terminatedAt after receipt released).2
    exact ⟨retired.2.1, retired.2.2⟩
  | aborted registration readAt abortedAt receipt read aborted released =>
    obtain ⟨native⟩ := source.abort registration before readAt read
    obtain ⟨allocationBefore, initialized, allocated⟩ := tentative_read_allocates_abort_cache (io .client)
      native.requests.transport.catching native.requests.transport.throwing owner child source.preGate.ordered source.preGate.custody
      registration before readAt read (source.preGate.read_scope names (io .client) owner child birthBefore birthAfter birth before)
    have retired := AbortRetirementSource.abort_receipt_retires_original_lease io partialIO native.custody native.prefixCustody
      native.custodyFrames native.cache native.cacheFrames registration (names.child child) (leases registration.token)
      native.requests native.scope native.stores allocationBefore initialized allocated
      (fun current stored contents => native.covered allocationBefore initialized current stored allocated contents)
      abortedAt after receipt released
    have absent := source.preGate.absent names (io .client) owner child birthBefore birthAfter birth (.tentative registration)
      before readAt read trivial reaped
    exact ⟨frame.kernel.absent _ reaped absent, retired⟩

def Retired (owner : LaunchCleanupOwner) (resources : LocalResources)
    (leases : ProcessGuard.RegistrationToken → Nat) (completion : LaunchCompletion) (state : ResourceState) : Prop :=
  RetainedLocalRetired owner resources state ∧ state.kernel.groupAlive resources.identity = false ∧
    ReceiptRetired leases state completion.custody

theorem Retired.advance (owner : LaunchCleanupOwner) (resources : LocalResources)
    (leases : ProcessGuard.RegistrationToken → Nat) (completion : LaunchCompletion) (before after : ResourceState)
    (retired : Retired owner resources leases completion before) (frame : ResourceAdvance [] before after) :
    Retired owner resources leases completion after :=
  ⟨retired.1.advance owner resources before after frame, frame.kernel.absent resources.identity retired.1.1 retired.2.1,
    retired.2.2.advance leases completion.custody before after frame⟩

theorem settlement_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (resources : LocalResources)
    (localControl : RetainedLocalControl names base (io .client) owner resources)
    (identity : resources.identity = names.child child)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (birthBefore birthAfter : ResourceState) (birth : owner.BeforeSpawn (io .client) child birthBefore birthAfter)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : owner.SettlesResources (io .client) before (.ok completion) after) :
    Retired owner resources leases completion after := by
  have locals := retained_settlement_local_retirement names base (io .client) owner resources localControl before after completion execution
  obtain ⟨childAfter, custodyAfter, pumpsAfter, runtimeAfter, childResult, childRan, custodyRan, pumpsRan, runtimeRan, targetRan, _⟩ :=
    settled_resources_provenance (io .client) owner before after completion execution
  obtain ⟨_, reaped, _⟩ := retained_child_settlement_refines names (io .client) owner resources.pid resources.identity resources.stdin
    localControl.child before childAfter childResult childRan
  have retired := custody_settlement_retires names base io partialIO owner child resources localControl leases source birthBefore birthAfter
    birth childAfter custodyAfter completion.custody (identity ▸ reaped) custodyRan
  have custodyFrame := localControl.custody_frame names base (io .client) owner resources childAfter custodyAfter completion.custody custodyRan
  have custodyReaped := custodyFrame.kernel.reaped (names.child child) (identity ▸ reaped)
  have pumpsFrame := retained_pumps_frame base (io .client) localControl.wire.runtime localControl.lifted localControl.taskFrames localControl.polling
    localControl.stdoutFrames localControl.stderrFrames owner custodyAfter pumpsAfter completion.stdout completion.stderr pumpsRan
  have runtimeFrame := retained_runtime_release_frame (io .client) localControl.wire.runtime owner resources.directory localControl.directory
    pumpsAfter runtimeAfter runtimeRan
  have targetFrame := retained_target_inactivation_frame (io .client) owner localControl.target runtimeAfter after targetRan
  have later := pumpsFrame.trans [] _ _ _ (runtimeFrame.trans [] _ _ _ targetFrame)
  exact ⟨locals, identity ▸ later.kernel.absent (names.child child) custodyReaped retired.1,
    retired.2.advance leases completion.custody custodyAfter after later⟩

theorem initialized_completion_cache_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (resources : LocalResources)
    (localControl : RetainedLocalControl names base (io .client) owner resources)
    (identity : resources.identity = names.child child)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (birthBefore birthAfter : ResourceState) (birth : owner.BeforeSpawn (io .client) child birthBefore birthAfter)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState (io .client))
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState (io .client) memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (completions : RetainedCompletionSource.WriterSource (io .client) memory partialIO prefixMemory exceptions owner)
    (publishedAt : ResourceState) (initialized : owner.InitializedCells (io .client) child birthAfter publishedAt) :
    owner.CompletionCell (fun mutex => ∀ current value, memory.contents mutex current value →
      CompletionCacheInvariant (fun state completion => Retired owner resources leases completion state) current value) := by
  obtain ⟨_, _, _, _, allocated, _⟩ := initialized
  obtain ⟨before, allocatedAt, allocated⟩ := allocated
  intro current value contents
  exact RetainedCompletionSource.source_execution_preserves (io .client) memory partialIO prefixMemory exceptions catching owner _
    (settlement_retires names base io partialIO owner child resources localControl identity leases source birthBefore birthAfter birth)
    (fun first last completion known changed => known.advance owner resources leases completion first last changed)
    (allocatedAt, none) (current, value) (by intro completion impossible; cases impossible)
    (completions.native.observed allocated (completions.covered before allocatedAt current value allocated contents) contents)

theorem close_checked_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (resources : LocalResources)
    (localControl : RetainedLocalControl names base (io .client) owner resources)
    (identity : resources.identity = names.child child)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (birthBefore birthAfter : ResourceState) (birth : owner.BeforeSpawn (io .client) child birthBefore birthAfter)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState (io .client)) (frames : CellFrames (io .client) memory)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState (io .client) memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (completions : RetainedCompletionSource.WriterSource (io .client) memory partialIO prefixMemory exceptions owner)
    (publishedAt : ResourceState) (initialized : owner.InitializedCells (io .client) child birthAfter publishedAt)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : (io .client).execute owner.closeChecked before (.ok completion) after) :
    Retired owner resources leases completion after := by
  have cached := initialized_completion_cache_retires names base io partialIO owner child resources localControl identity leases source
    birthBefore birthAfter birth memory prefixMemory exceptions catching completions publishedAt initialized
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    close_checked_has_locked_execution (io .client) memory owner before after completion execution
  have retired : Retired owner resources leases completion last := by
    rcases close_body_cached_or_fresh (io .client) memory owner (first, initial) (last, final) completion ran with
      ⟨same, unchanged⟩ | ⟨settleBefore, settleAfter, _, settled, unchanged⟩
    · have retired := cached first initial locked.2.2.1 completion same
      have sameWorld := congrArg Prod.fst unchanged
      dsimp only at sameWorld
      exact sameWorld ▸ retired
    · have retired := settlement_retires names base io partialIO owner child resources localControl identity leases source
        birthBefore birthAfter birth settleBefore settleAfter completion settled
      have sameWorld := congrArg Prod.fst unchanged
      dsimp only at sameWorld
      exact sameWorld ▸ retired
  exact retired.advance owner resources leases completion last after (frames.leave _ _ _ locked.2.1)

structure LocalBasis (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names io partialIO owner child) where
  runtime : Machine.PrefixLoopBoundary io partialIO
  exceptions : ExceptionBoundary IO io
  catching : PrefixCatchBoundary IO io partialIO exceptions
  scheduler : TaskEffects.StartBoundary base io partialIO
  memory : (cell : Type) → Memory.Boundary cell ResourceState io
  files : LaunchResources.NativeBoundary io
  allocation : LaunchResources.AllocationFrames io
  administrative : RetainedControlSource.AdministrativeControl names base io partialIO owner child roots
  preparation : LaunchResources.LocalPreparationBoundary io owner
  publication : LaunchResources.LocalPublicationBoundary io memory owner
  directories : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
    Nonempty (LocalControlSource.DirectorySource io partialIO directory readyName closeDescriptor mutex))
  before : ResourceState
  spawnedAt : ResourceState
  workersAt : ResourceState
  birth : owner.BeforeSpawn io child before spawnedAt
  published : owner.BeforeWorkers io child spawnedAt workersAt

structure LocalSource (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names io partialIO owner child)
    extends LocalBasis names base io partialIO owner child roots where
  firstFrames : WorkerReferenceSource.FirstStartFrames base io partialIO scheduler owner child workersAt
  workers : ∀ stream, owner.PumpCell stream (fun log destination =>
    Nonempty (WorkerReferenceSource.ReferenceSource names base io partialIO administrative.tasks
      (administrative.references stream) owner child log destination workersAt))

structure FirstCallbacks (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (scheduler : TaskEffects.StartBoundary base io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (workersAt : ResourceState) where
  controls : owner.PumpCell .stderr (fun log _ => Nonempty (ContainmentCallbackSource.Control io partialIO [log] owner child))
  native : owner.PumpCell .stderr (fun log _ => PumpPrefixBoundary io partialIO [log])
  administrative : owner.PumpCell .stderr (fun log _ =>
    ∀ before after, scheduler.administrative before after → ResourceAdvance [log] before after)
  publication : owner.PumpCell .stderr (fun log _ => owner.PumpCell .stdout (fun _ destination =>
    ∀ value before after, io.execute (destination.set value) before () after → ResourceAdvance [log] before after))
  external : owner.PumpCell .stderr (fun log _ => owner.PumpCell .stdout (fun stdout destination =>
    ∀ sink endAction contain atCall worker,
      io.execute (PumpEffects.startPublished child .stdout stdout sink endAction contain destination) workersAt worker atCall →
        ContainmentCallbackSource.ExternalCallbacks io partialIO [log] sink endAction))
  source : owner.PumpCell .stdout (fun log destination => ∀ sink endAction contain atCall worker,
    io.execute (PumpEffects.startPublished child .stdout log sink endAction contain destination) workersAt worker atCall →
      owner.ContainmentAction (fun action => contain = action))

structure ReferenceCallbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io) (stream : OutputStream)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (log : ProcessGuard.Posix.Fd)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (workersAt : ResourceState) where
  scope : WorkerReferenceSource.Scope ResourceState stream destination
  stores : WorkerReferenceSource.NativeStores io partialIO memory child log destination scope
  covered : ∀ allocationBefore initialized current worker,
    io.execute (IO.mkRef (none : Option (PumpEffects.Worker stream))) allocationBefore destination initialized →
    memory.contents destination current (some worker) → scope.covers initialized current
  caller : ∀ sink endAction contain worker
    (publication : WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker),
    WorkerReferenceSource.StartContext io owner child stream workersAt publication.before
  callbacks : ∀ sink endAction contain worker,
    WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker →
    owner.ContainmentAction (fun action => contain = action)
  control : ContainmentCallbackSource.Control io partialIO [] owner child
  external : ∀ sink endAction contain worker,
    WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker →
    ∀ owned, ContainmentCallbackSource.ExternalCallbacks io partialIO [owned] sink endAction
  native : ContainmentCallbackSource.PumpPrimitives names io
  frames : ∀ owned, PumpPrefixBoundary io partialIO [owned]
  transfer : ∀ sink endAction contain lease task initial startedAt,
    tasks.origin task (runPump child stream log sink endAction contain) initial →
    initial.descriptors log = some lease →
    tasks.begins task (runPump child stream log sink endAction contain) initial startedAt → startedAt.descriptors log = some lease
  join : ∀ (task : Task (Except IO.Error (Except Managed.Error (PumpEffects.Success stream)))) first last,
    tasks.finishes task first last → ResourceAdvance [] first last

theorem local_source_from_callbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (roots : PublicationCallerSource.RootSource names io partialIO owner child)
    (basis : LocalBasis names base io partialIO owner child roots)
    (first : FirstCallbacks base io partialIO basis.scheduler owner child basis.workersAt)
    (workers : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (ReferenceCallbacks names base io partialIO basis.administrative.tasks stream
        (basis.administrative.references stream) owner child log destination basis.workersAt))) :
    Nonempty (LocalSource names base io partialIO owner child roots) := by
  refine ⟨{ basis with
    firstFrames := ContainmentCallbackSource.first_start_frames_from_callbacks base io partialIO basis.scheduler owner child basis.workersAt
      first.controls first.native first.administrative first.publication first.external first.source
    workers := ?_
  }⟩
  intro stream
  cases stream with
  | stdout =>
    obtain ⟨callbacks⟩ := workers .stdout
    exact ⟨ContainmentCallbackSource.referenceSourceFromCallbacks names base io partialIO basis.runtime basis.exceptions basis.catching
      basis.administrative.tasks _ (basis.administrative.references _) owner child _ _ basis.workersAt callbacks.scope
      callbacks.stores callbacks.covered callbacks.caller callbacks.callbacks callbacks.control callbacks.external callbacks.native callbacks.frames
      callbacks.transfer callbacks.join⟩
  | stderr =>
    obtain ⟨callbacks⟩ := workers .stderr
    exact ⟨ContainmentCallbackSource.referenceSourceFromCallbacks names base io partialIO basis.runtime basis.exceptions basis.catching
      basis.administrative.tasks _ (basis.administrative.references _) owner child _ _ basis.workersAt callbacks.scope
      callbacks.stores callbacks.covered callbacks.caller callbacks.callbacks callbacks.control callbacks.external callbacks.native callbacks.frames
      callbacks.transfer callbacks.join⟩

theorem source_close_retires (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (locals : LocalSource names base (io .client) partialIO owner child source.roots)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState (io .client)) (frames : CellFrames (io .client) memory)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState (io .client) memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (completions : RetainedCompletionSource.WriterSource (io .client) memory partialIO prefixMemory exceptions owner)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : (io .client).execute owner.closeChecked before (.ok completion) after) :
    ∃ resources, resources.pid = child.pid ∧ resources.identity = names.child child ∧ resources.stdin = names.stdin child ∧
      Retired owner resources leases completion after := by
  obtain ⟨resources, pid, identity, stdin, ⟨control⟩⟩ := RetainedControlSource.birth_publication_local_control names base (io .client)
    partialIO locals.runtime locals.exceptions locals.catching locals.scheduler locals.memory locals.files locals.allocation
    owner child source.roots locals.administrative locals.preparation locals.publication locals.directories
    locals.before locals.spawnedAt locals.workersAt locals.birth locals.published locals.firstFrames locals.workers
  obtain ⟨publishedAt, initialized⟩ := LocalControlSource.birth_publication_initializes_cells (io .client) owner child
    locals.before locals.spawnedAt locals.workersAt locals.birth locals.published
  exact ⟨resources, pid, identity, stdin, close_checked_retires names base io partialIO owner child resources control identity leases source
    locals.before locals.spawnedAt locals.birth memory frames prefixMemory exceptions catching completions publishedAt initialized
    before after completion execution⟩

theorem source_close_retires_from_callbacks (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (leases : ProcessGuard.RegistrationToken → Nat) (source : CustodySource names io partialIO owner child leases)
    (basis : LocalBasis names base (io .client) partialIO owner child source.roots)
    (first : FirstCallbacks base (io .client) partialIO basis.scheduler owner child basis.workersAt)
    (workers : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (ReferenceCallbacks names base (io .client) partialIO basis.administrative.tasks stream
        (basis.administrative.references stream) owner child log destination basis.workersAt)))
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState (io .client)) (frames : CellFrames (io .client) memory)
    (prefixMemory : Memory.PrefixBoundary (Option LaunchCompletion) ResourceState (io .client) memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option LaunchCompletion) IO) memory.atomic prefixMemory.atomic exceptions)
    (completions : RetainedCompletionSource.WriterSource (io .client) memory partialIO prefixMemory exceptions owner)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : (io .client).execute owner.closeChecked before (.ok completion) after) :
    ∃ resources, resources.pid = child.pid ∧ resources.identity = names.child child ∧ resources.stdin = names.stdin child ∧
      Retired owner resources leases completion after := by
  obtain ⟨locals⟩ := local_source_from_callbacks names base (io .client) partialIO owner child source.roots basis first workers
  exact source_close_retires names base io partialIO owner child leases source locals memory frames prefixMemory exceptions catching
    completions before after completion execution

end Process.RetainedOwnershipSource
