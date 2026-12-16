module

public import Process.CompletionRootSource
public import Process.ReleaseCacheSource
import all Process.Managed
import all Process.RootCacheSource
import all Process.CompletionRootSource
import all Process.ReleaseCacheSource

public section

namespace Process.PublicationCallerSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionRootSource Process.RootCacheSource
open Process.ReleaseCacheSource

structure RootSource (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) where
  native : RootBoundary names io
  children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io
  childIO : MonadSemantics IO ChildRetirement.State
  childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State
  childPartialIO : PrefixSemantics IO childIO
  childPartial : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic
  childExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic
  childCatching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic childPartial childExceptions
  childLocking : ChildRetirement.LockBoundary io childAtomic
  memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io
  prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO
  exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic
  catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic prefixMemory.atomic exceptions
  childSources : owner.ChildReleaseControl (fun childMutex released closeHandle _ =>
    Nonempty (ChildPrefixSource.NativeControl names io childIO childAtomic childPartialIO childPartial
      childExceptions childLocking children childMutex released closeHandle child))
  source : owner.RootProducersControl (fun wait poll => owner.RootControl (fun mutex _ =>
    Nonempty (RootCacheSource.WriterSource io memory partialIO prefixMemory exceptions wait poll child mutex)))
  frames : owner.RootControl (fun mutex _ => ∀ first last,
    memory.leave mutex first last → ResourceAdvance [] first last)
  spawnedAt : ResourceState
  publishedAt : ResourceState
  initialized : owner.InitializedCells io child spawnedAt publishedAt

theorem RootSource.permission (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : RootSource names io partialIO owner child) :
    owner.RootCallbacksControl (fun _ ready => ∀ before permittedAt,
      io.execute ready before true permittedAt → permittedAt.kernel.rootReaped (names.child child) = true) :=
  initialized_permission_from_native_sources names io source.native source.children source.childIO source.childAtomic
    source.childPartialIO source.childPartial source.childExceptions source.childCatching source.childLocking source.memory partialIO
    source.prefixMemory source.exceptions source.catching owner child source.childSources source.source source.frames
    source.spawnedAt source.publishedAt source.initialized

theorem RootSource.observations (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : RootSource names io partialIO owner child)
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr) :
    (∀ before after root, handle.WaitsRoot io before root after → Known child.pid (names.child child) after root) ∧
    (∀ before after root, handle.PollsRoot io before root after → Known child.pid (names.child child) after root) ∧
    (∀ before after root, handle.ReadsCachedRoot io before root after → Known child.pid (names.child child) after root) := by
  have children := (ChildPrefixSource.initialized_owner_controls names io source.childIO source.childAtomic
    source.childPartialIO source.childPartial source.childExceptions source.childCatching source.childLocking source.children
    owner child source.childSources source.spawnedAt source.publishedAt source.initialized).1
  have knowledge := initialized_owner_contents_refine_knowledge names io source.native source.children source.memory partialIO
    source.prefixMemory source.exceptions source.catching owner child.pid (names.child child) (names.stdin child) child rfl rfl
    children source.source source.spawnedAt source.publishedAt source.initialized
  exact ⟨
    fun before after root ran => launched_wait_refines_reaping names io source.native source.children source.memory owner handle registration
      stdout stderr child.pid (names.child child) (names.stdin child) launched children ⟨knowledge, source.frames⟩ before after root ran,
    fun before after root ran => launched_poll_refines_reaping names io source.native source.children source.memory owner handle registration
      stdout stderr child.pid (names.child child) (names.stdin child) launched children ⟨knowledge, source.frames⟩ before after root ran,
    fun before after root ran => launched_cached_root_refines_reaping io source.memory owner handle registration
      stdout stderr child.pid (names.child child) launched ⟨knowledge, source.frames⟩ before after root ran⟩

structure OperationSource (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (handle : Handle) where
  memory : Memory.Boundary OperationState ResourceState io
  prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO
  exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic
  catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions
  native : ReapingBoundary io partialIO
  references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io
  referenceSources : ∀ reference, Observer.Control io partialIO references handle reference
  source : CompletionRootSource.WriterSource io memory partialIO prefixMemory exceptions handle
  initialized : CompletionRootSource.Initialized io handle

/-- The three private producer families for a launched handle's release cache. -/
inductive Caller (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (handle : Handle) (operations : OperationSource io partialIO handle)
    (action : Action) (releasedAt : ResourceState) : Prop where
  | retained : owner.RootCallbacksControl (fun probe ready => action = .terminate probe ready) →
      Caller io partialIO owner handle operations action releasedAt
  | observing (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
      (allocationBefore allocatedAt : ResourceState)
      (allocated : io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation)))
        allocationBefore reference allocatedAt)
      (callbacks : Observer.Callbacks handle reference (fun probe ready => action = .terminate probe ready)) :
      Caller io partialIO owner handle operations action releasedAt
  | finishing (selected : action = .afterRootExit)
      (context : CleanupContext io operations.memory partialIO handle releasedAt) :
      Caller io partialIO owner handle operations action releasedAt

theorem caller_permission_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (roots : RootSource names io partialIO owner child)
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : OperationSource io partialIO handle) (action : Action) (before releasedAt : ResourceState)
    (origin : Caller io partialIO owner handle operations action releasedAt)
    (permitted : io.execute action.mayRelease before true releasedAt) :
    releasedAt.kernel.rootReaped (names.child child) = true := by
  have observed := roots.observations names io partialIO owner child handle registration stdout stderr launched
  cases origin with
  | retained source =>
    have permission := roots.permission names io partialIO owner child
    dsimp only [LaunchCleanupOwner.RootCallbacksControl] at source permission
    rw [source] at permitted
    exact permission before releasedAt permitted
  | observing reference allocationBefore allocatedAt allocated callbacks =>
    dsimp only [Observer.Callbacks] at callbacks
    rw [callbacks] at permitted
    exact Observer.permission_refines_reaping io partialIO operations.references handle child.pid (names.child child)
      reference (operations.referenceSources reference) observed.2.1 allocationBefore allocatedAt before releasedAt allocated permitted
  | finishing action context =>
    exact cleanup_context_refines_reaping io operations.memory partialIO operations.prefixMemory operations.exceptions operations.catching
      operations.native handle child.pid (names.child child) operations.references operations.referenceSources observed.2.2 observed.2.1
      operations.source operations.initialized releasedAt context

structure ReleaseSite (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (registration : Guard.Registration.Registration)
    (call : PublicationCall io partialIO custody prefixCustody registration) where
  permittedAt : ResourceState
  releasedAt : ResourceState
  checked : Guard.Client.Client.CheckedRelease registration.token
  permitted : io.execute call.action.mayRelease permittedAt true releasedAt
  released : checked.value = .ok .released
  requested : registration.ClientProperty (fun client =>
    io.execute (client.releaseChecked registration.token) releasedAt checked call.invokedAt.1)

/-- Native call-stack provenance associates a private cache writer with its
enclosing managed activation and the selected nested client call. -/
structure NativeCallers (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (owner : LaunchCleanupOwner) (handle : Handle) (operations : OperationSource io partialIO handle)
    (registration : Guard.Registration.Registration) (scope : PublicationScope ResourceState registration) : Prop where
  origin : ∀ (call : PublicationCall io partialIO custody prefixCustody registration),
    scope.caller call.action call.before → ∀ site : ReleaseSite io partialIO custody prefixCustody registration call,
      Caller io partialIO owner handle operations call.action site.releasedAt

theorem publication_release_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (roots : RootSource names io partialIO owner child)
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : OperationSource io partialIO handle)
    (scope : PublicationScope ResourceState registration)
    (native : NativeCallers io partialIO custody prefixCustody owner handle operations registration scope)
    (call : PublicationCall io partialIO custody prefixCustody registration)
    (source : scope.caller call.action call.before) :
    ∃ (releasedAt : ResourceState) (checked : Guard.Client.Client.CheckedRelease registration.token),
      releasedAt.kernel.rootReaped (names.child child) = true ∧ checked.value = .ok .released ∧
      registration.ClientProperty (fun client =>
        io.execute (client.releaseChecked registration.token) releasedAt checked call.invokedAt.1) := by
  obtain ⟨permittedAt, releasedAt, checked, permitted, released, requested⟩ :=
    call.release_invocation io partialIO runtime custody prefixCustody catching registration
  let site : ReleaseSite io partialIO custody prefixCustody registration call :=
    ⟨permittedAt, releasedAt, checked, permitted, released, requested⟩
  have origin := native.origin call source site
  exact ⟨releasedAt, checked, caller_permission_refines_reaping names io partialIO owner child roots handle registration
    stdout stderr launched operations call.action permittedAt releasedAt origin permitted, released, requested⟩

/-- A successful registered (uncached) cleanup has a concrete two-event
prefix before publishing the receipt. Both events come from the actual
registration critical section. -/
private theorem registered_publication
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (registration : Guard.Registration.Registration)
    (before after : ResourceState × Model.GuardedGroup.State) (registered : before.2.phase = .registered)
    (ran : registration.ExecutesFinishBody (Action.afterRootExit.invoke registration)
      custody.atomic before (.ok ()) after) :
    ∃ call : PublicationCall io partialIO custody prefixCustody registration,
      call.action = .afterRootExit ∧ call.before = before ∧ call.storeAt = after ∧
      call.trace = [⟨_, .readState, before.2⟩, ⟨_, .perform, .ok call.receipt⟩] := by
  have execution := (interpreter_is_finish_body custody.atomic registration .afterRootExit before after (.ok ())).mp ran
  obtain ⟨readAt, state, read, continued⟩ := custody.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := custody.get_inv read
  cases unchanged
  subst state
  dsimp only at continued
  rw [registered] at continued
  obtain ⟨invokedAt, result, acted, continued⟩ := custody.atomic.bind_inv continued
  cases result with
  | error error =>
    obtain ⟨_, _, _, returned⟩ := custody.atomic.bind_inv continued
    cases (custody.atomic.pure_inv returned).1
  | ok receipt =>
    obtain ⟨publishedAt, _, published, continued⟩ := custody.atomic.bind_inv continued
    obtain ⟨storedAt, _, stored, returned⟩ := custody.atomic.bind_inv continued
    have sameWorld := (custody.atomic.pure_inv returned).2.trans (custody.set_inv stored)
    refine ⟨{
      action := .afterRootExit
      receipt
      before
      invokedAt
      storeAt := after
      trace := [⟨_, .readState, before.2⟩, ⟨_, .perform, .ok receipt⟩]
      source := prefixCustody.atomic.returned ran
      invocation := .step ?_
      observations := .cons read (.cons acted .nil)
      publishing := ?_
    }, rfl, rfl, rfl, rfl⟩
    · simp only [registered]
      exact .step (.here rfl)
    · rw [sameWorld]
      exact partialIO.returned (custody.lift_inv published).2

/-- Non-vacuity for a fresh natural exit. The native inputs are successful
executions of the two critical sections, the acquired cells, and the position
of the successful client request inside that finish. No caller, entry, source
invocation, cache publication, or reaping fact is assumed. -/
theorem normal_release_witness
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State ResourceState io custody partialIO)
    (catching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.atomic)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (roots : RootSource names io partialIO owner child)
    (handle : Handle) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (launched : handle.LaunchedFrom owner registration stdout stderr)
    (operations : OperationSource io partialIO handle)
    (root : RootEffects.Observation) (acquired : ResourceState) (final : ResourceState × OperationState)
    (completion : Completion)
    (contents : handle.OperationCell (fun mutex => operations.memory.contents mutex acquired .live))
    (completed : handle.ExecutesAwaitBody operations.memory.atomic root (acquired, .live) (.ok completion) final)
    (before after : ResourceState × Model.GuardedGroup.State) (registered : before.2.phase = .registered)
    (ran : registration.ExecutesFinishBody (Action.afterRootExit.invoke registration)
      custody.atomic before (.ok ()) after)
    (nested : ∀ entered invokedAt releasedAt receipt (checked : Guard.Client.Client.CheckedRelease registration.token),
      handle.ReadsCachedRoot io acquired root entered →
      handle.Finishes io root none entered completion final.1 →
      io.execute (Action.afterRootExit.invoke registration) before.1 (.ok receipt) invokedAt →
      checked.value = .ok .released →
      registration.ClientProperty (fun client =>
        io.execute (client.releaseChecked registration.token) releasedAt checked invokedAt) →
      FinishDescendant io partialIO handle root none entered releasedAt) :
    ∃ (scope : PublicationScope ResourceState registration)
      (call : PublicationCall io partialIO custody prefixCustody registration),
      call.action = .afterRootExit ∧ call.before = before ∧ call.storeAt = after ∧
      call.trace = [⟨_, .readState, before.2⟩, ⟨_, .perform, .ok call.receipt⟩] ∧
      scope.caller call.action call.before ∧
      NativeCallers io partialIO custody prefixCustody owner handle operations registration scope ∧
      ∃ (entered releasedAt : ResourceState) (checked : Guard.Client.Client.CheckedRelease registration.token),
        Entry io handle (.await root) root none (acquired, .live) (entered, .exited root none) ∧
        operations.memory.atomic.execute (FinishAction handle root none)
          (entered, .exited root none) (.ok completion) final ∧
        handle.Finishes io root none entered completion final.1 ∧
        FinishDescendant io partialIO handle root none entered releasedAt ∧
        Caller io partialIO owner handle operations .afterRootExit releasedAt ∧
        releasedAt.kernel.rootReaped (names.child child) = true ∧ checked.value = .ok .released ∧
        registration.ClientProperty (fun client =>
          io.execute (client.releaseChecked registration.token) releasedAt checked call.invokedAt.1) := by
  obtain ⟨retained, entered, executed, origin⟩ := CompletionSource.await_body_finish_source
    io operations.memory handle root (acquired, .live) final completion completed
  rcases origin with impossible | ⟨_, rfl, read⟩
  · cases impossible
  have finished := (CompletionSource.finish_publish_success io operations.memory handle root none
    (entered, .exited root none) final completion executed).1
  have entry := live_finish_entry io handle root acquired entered read
  let scope : PublicationScope ResourceState registration := {
    covers := fun _ _ => True
    caller := fun action start => action = .afterRootExit ∧ start = before
  }
  have caller : ∀ (call : PublicationCall io partialIO custody prefixCustody registration),
      scope.caller call.action call.before → ∀ releasedAt (checked : Guard.Client.Client.CheckedRelease registration.token),
      checked.value = .ok .released →
      registration.ClientProperty (fun client =>
        io.execute (client.releaseChecked registration.token) releasedAt checked call.invokedAt.1) →
      FinishDescendant io partialIO handle root none entered releasedAt ∧
      Caller io partialIO owner handle operations .afterRootExit releasedAt := by
    intro call selected releasedAt checked released requested
    have performed := (publication_invocation_requires_success io custody catching registration
      call.action call.before call.invokedAt call.receipt call.trace call.invocation call.observations).2
    rw [selected.1, selected.2] at performed
    have descendant := nested entered call.invokedAt.1 releasedAt call.receipt checked read finished performed released requested
    exact ⟨descendant, .finishing rfl {
      Result := Except Error Completion
      writer := .await root
      root
      retained := none
      acquired := (acquired, .live)
      atCall := (entered, .exited root none)
      contents
      called := entry
      descendant
    }⟩
  have native : NativeCallers io partialIO custody prefixCustody owner handle operations registration scope := by
    constructor
    intro call source site
    rw [source.1]
    exact (caller call source site.releasedAt site.checked site.released site.requested).2
  obtain ⟨call, normal, first, last, trace⟩ := registered_publication io partialIO custody prefixCustody registration
    before after registered ran
  have source : scope.caller call.action call.before := ⟨normal, first⟩
  obtain ⟨releasedAt, checked, reaped, released, requested⟩ := publication_release_refines_reaping names io partialIO
    runtime custody prefixCustody catching owner child roots handle registration stdout stderr launched operations scope
    native call source
  obtain ⟨descendant, origin⟩ := caller call source releasedAt checked released requested
  exact ⟨scope, call, normal, first, last, trace, source, native, entered, releasedAt, checked, entry,
    executed, finished, descendant, origin, reaped, released, requested⟩

end Process.PublicationCallerSource
