module

public import Process.LocalControlSource
import all Process.Managed
import all Process.CompletionSource
import all Process.LaunchResources

public section

namespace Process.WorkerReferenceSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource Process.LaunchResources
open ProcessGuard.Posix

inductive Operation (stream : OutputStream) : Type → Type where
  | start : Operation stream (PumpEffects.Worker stream)
  | publish (worker : PumpEffects.Worker stream) : Operation stream Unit

def invoke (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) : Operation stream α → IO α
  | .start => liftM (PumpEffects.startWorker child stream log sink endAction contain)
  | .publish worker => destination.set (some worker)

def program (stream : OutputStream) : Program (Operation stream) (PumpEffects.Worker stream) :=
  .call .start fun worker => .call (.publish worker) fun _ => .done worker

theorem progress_has_source_steps (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (before after : world)
    (execution : partialIO.progress (PumpEffects.startPublished child stream log sink endAction contain destination)
      before after) :
    Program.Prefix (program stream) io partialIO (invoke child stream log sink endAction contain destination) before after := by
  rcases partialIO.bind_inv execution with starting | ⟨startedAt, worker, started, continued⟩
  · exact .invoking [] .start before .here .nil starting
  · rcases partialIO.bind_inv continued with publishing | ⟨publishedAt, ignored, published, returned⟩
    · exact .invoking [⟨_, .start, worker⟩] (.publish worker) startedAt (.step .here) (.cons started .nil) publishing
    · cases ignored
      have unchanged := partialIO.pure_inv returned
      subst after
      exact .completed [⟨_, .start, worker⟩, ⟨_, .publish worker, ()⟩] worker (.call (.call .done))
        (.cons started (.cons published .nil))

def Operation.Publishes (worker : PumpEffects.Worker stream) : Operation stream α → Prop
  | .publish actual => actual = worker
  | _ => False

theorem publishing_requires_start (io : MonadSemantics IO world)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (worker : PumpEffects.Worker stream)
    (before atCall : world) (trace : List (Event (Operation stream)))
    (invoked : InvokesWhere (Operation.Publishes worker) (program stream) trace)
    (observed : Observes (fun {α} first (operation : Operation stream α) result last =>
      io.execute (invoke child stream log sink endAction contain destination operation) first result last) before trace atCall) :
    io.execute (liftM (PumpEffects.startWorker child stream log sink endAction contain)) before worker atCall := by
  cases invoked with
  | here impossible => cases impossible
  | step invoked =>
    cases observed with
    | cons started observed =>
      cases invoked with
      | here same =>
        cases same
        cases observed
        exact started
      | step impossible => cases impossible

structure Publication (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (worker : PumpEffects.Worker stream) where
  before : world
  invokedAt : world
  storedAt : world
  trace : List (Event (Operation stream))
  source : partialIO.progress (PumpEffects.startPublished child stream log sink endAction contain destination) before storedAt
  invoked : InvokesWhere (Operation.Publishes worker) (program stream) trace
  observed : Observes (fun {α} first (operation : Operation stream α) result last =>
    io.execute (invoke child stream log sink endAction contain destination operation) first result last) before trace invokedAt
  stored : partialIO.progress (destination.set (some worker)) invokedAt storedAt

theorem publication_refines_worker_ownership
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (partialIO : PrefixSemantics IO io) (tasks : TaskEffects.Boundary base io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd) (lease : Nat)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (worker : PumpEffects.Worker stream)
    (control : WorkerLaunchResources names base io tasks child stream log lease sink endAction contain)
    (publication : Publication io partialIO child stream log sink endAction contain destination worker)
    (owned : publication.before.descriptors log = some lease) :
    WorkerInvariant names base io tasks (names.handle (PumpEffects.source child stream)) lease worker := by
  have started := publishing_requires_start io child stream log sink endAction contain destination worker
    publication.before publication.invokedAt publication.trace publication.invoked publication.observed
  obtain ⟨_, _, origin⟩ := startWorker_io_has_origin base io tasks child stream log sink endAction contain
    publication.before publication.invokedAt worker (lifted.lift_inv started)
  exact ⟨{
    child := child
    log := log
    lease := lease
    sink := sink
    endAction := endAction
    contain := contain
    initial := publication.before
    native := control.native
    origin := origin
    transferred := fun first began => control.transfer worker.task publication.before first origin owned began
    joined := fun first last finished => control.join worker.task first last finished
  }, rfl, rfl⟩

structure Scope (world : Type) (stream : OutputStream)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) where
  covers : world → world → Prop

/-- A retained worker reference contains a value from its actual source publication. -/
structure NativeStores (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) world io)
    (child : IO.Process.Child PipedConfig) (log : Fd)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (scope : Scope world stream destination) : Prop where
  latest : ∀ {before initialized current worker},
    io.execute (IO.mkRef (none : Option (PumpEffects.Worker stream))) before destination initialized →
    scope.covers initialized current → memory.contents destination current (some worker) →
    ∃ (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit),
      Nonempty (Publication io partialIO child stream log sink endAction contain destination worker)

def StartContext (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (initialized atCall : world) : Prop :=
  match stream with
  | .stdout => atCall = initialized
  | .stderr => owner.PumpCell .stdout (fun log destination =>
      ∃ (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit) (worker : PumpEffects.Worker .stdout),
        io.execute (PumpEffects.startPublished child .stdout log sink endAction contain destination) initialized worker atCall)

structure ReferenceSource (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (log : Fd)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (workersAt : ResourceState) where
  scope : Scope ResourceState stream destination
  native : NativeStores io partialIO memory child log destination scope
  covered : ∀ allocationBefore initialized current worker,
    io.execute (IO.mkRef (none : Option (PumpEffects.Worker stream))) allocationBefore destination initialized →
    memory.contents destination current (some worker) → scope.covers initialized current
  caller : ∀ sink endAction contain worker
    (publication : Publication io partialIO child stream log sink endAction contain destination worker),
    StartContext io owner child stream workersAt publication.before
  resources : ∀ sink endAction contain worker
    (_publication : Publication io partialIO child stream log sink endAction contain destination worker) lease,
    Nonempty (WorkerLaunchResources names base io tasks child stream log lease sink endAction contain)

theorem reference_refines_worker_ownership
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (partialIO : PrefixSemantics IO io) (tasks : TaskEffects.Boundary base io)
    (stream : OutputStream) (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (log : Fd) (lease : Nat)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (workersAt : ResourceState)
    (source : ReferenceSource names base io partialIO tasks memory owner child log destination workersAt)
    (bindings : ∀ atCall, StartContext io owner child stream workersAt atCall → atCall.descriptors log = some lease)
    (allocationBefore initialized current : ResourceState) (worker : PumpEffects.Worker stream)
    (allocated : io.execute (IO.mkRef (none : Option (PumpEffects.Worker stream))) allocationBefore destination initialized)
    (contents : memory.contents destination current (some worker)) :
    WorkerInvariant names base io tasks (names.handle (PumpEffects.source child stream)) lease worker := by
  obtain ⟨sink, endAction, contain, publication⟩ := source.native.latest allocated
    (source.covered allocationBefore initialized current worker allocated contents) contents
  obtain ⟨publication⟩ := publication
  obtain ⟨control⟩ := source.resources sink endAction contain worker publication lease
  exact publication_refines_worker_ownership names base io lifted partialIO tasks child stream log lease
    sink endAction contain destination worker control publication
    (bindings publication.before (source.caller sink endAction contain worker publication))

def FirstStartFrames (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (scheduler : TaskEffects.StartBoundary base io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (workersAt : ResourceState) : Prop :=
  owner.PumpCell .stderr (fun stderrLog _ => owner.PumpCell .stdout (fun stdoutLog destination =>
    ∀ sink endAction contain beforeStderr worker,
      io.execute (PumpEffects.startPublished child .stdout stdoutLog sink endAction contain destination)
        workersAt worker beforeStderr →
      WorkerStartControl base io partialIO scheduler [stderrLog] .stdout sink endAction contain destination))

theorem initialized_references_refine_ownership
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (references : (stream : OutputStream) → Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (workersAt spawnedAt publishedAt : ResourceState)
    (initial : LiveLocalDescriptors owner workersAt)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt)
    (firstFrames : FirstStartFrames base io partialIO scheduler owner child workersAt)
    (sources : ∀ stream, owner.PumpCell stream (fun log destination =>
      Nonempty (ReferenceSource names base io partialIO tasks (references stream) owner child log destination workersAt))) :
    ∃ stdoutLease stderrLease,
      RetainedPumpInvariant names base io tasks (references .stdout) (references .stderr) owner
        (names.handle (PumpEffects.source child .stdout)) stdoutLease
        (names.handle (PumpEffects.source child .stderr)) stderrLease := by
  obtain ⟨stdoutLease, stdoutBound, _⟩ := initial.1 owner.resources.stdoutLog (by simp)
  obtain ⟨stderrLease, stderrBound, _⟩ := initial.1 owner.resources.stderrLog (by simp)
  obtain ⟨stdoutSource⟩ := sources .stdout
  obtain ⟨stderrSource⟩ := sources .stderr
  obtain ⟨stdoutAllocationBefore, stdoutInitialized, stdoutAllocated⟩ := initialized.2.2.2.2.2.2.1
  obtain ⟨stderrAllocationBefore, stderrInitialized, stderrAllocated⟩ := initialized.2.2.2.2.2.2.2.1
  refine ⟨stdoutLease, stderrLease, ?_, ?_⟩
  · intro current worker contents
    apply reference_refines_worker_ownership names base io lifted partialIO tasks .stdout (references .stdout)
      owner child _ stdoutLease _ workersAt stdoutSource ?_ stdoutAllocationBefore stdoutInitialized current worker stdoutAllocated contents
    intro atCall context
    exact context ▸ stdoutBound
  · intro current worker contents
    apply reference_refines_worker_ownership names base io lifted partialIO tasks .stderr (references .stderr)
      owner child _ stderrLease _ workersAt stderrSource ?_ stderrAllocationBefore stderrInitialized current worker stderrAllocated contents
    intro atCall context
    obtain ⟨sink, endAction, contain, stdout, started⟩ := context
    have control := firstFrames sink endAction contain atCall stdout started
    have changed := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
      [owner.resources.stderrLog] control.administrative control.native child .stdout _ sink endAction contain control.callbacks
      (by simpa using initial.2.2.2) _ control.publication workersAt atCall stdout started
    exact (changed.descriptors owner.resources.stderrLog (by simp)).trans stderrBound

end Process.WorkerReferenceSource
