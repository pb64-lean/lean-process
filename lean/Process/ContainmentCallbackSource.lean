module

public import Process.ContainmentResources
public import Process.GateRequestSource
public import Process.SourceHistory
public import Process.WorkerReferenceSource
import all Process.Managed
import all Process.ContainmentResources
import all Process.Memory
import all Process.Effect
import all Process.Guard.Registration
import all Process.WorkerReferenceSource
import all Process.LocalControlSource
import all Process.CompletionSource

public section

namespace Process.ContainmentCallbackSource

open Process.Effect Process.Managed Process.Settlement Process.LaunchResources Process.ContainmentResources
open ProcessGuard.Posix

structure GateOrigin (io : MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (hook : Guard.Registration.Error → IO Unit) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (registration : Guard.Registration.Registration) where
  registrar : Guard.Registration.Registrar
  clientEq : registrar.client = client
  hookEq : registrar.containmentFailure = hook
  directory : Fd
  name : String
  ready : ReadyEffects.Accepted directory name child.pid
  group : ProcessGuard.ProcessGroupId
  before : ResourceState
  atCall : ResourceState
  trace : List (Event GateEffects.Operation)
  followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration)
  observed : Observes (fun first operation result last =>
    GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall

theorem gate_origin_borrows (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (owned : List Fd) (callbacks : CallbackControl io partialIO owned)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (separate : client.descriptor ∉ owned)
    (hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (registration : Guard.Registration.Registration)
    (origin : GateOrigin io client hook owner child registration) :
    owner.RootCallbacksControl (fun probe ready =>
      BorrowedTarget io partialIO owned (.guarded registration probe ready)) := by
  have clientOriginal := (GatePrefixSource.gate_has_actual_register_request io catching throwing custody origin.registrar
    child owner origin.directory origin.name origin.ready origin.group registration origin.before origin.atCall origin.trace
    origin.followed origin.observed).2.2.1
  have hookOriginal := GateRequestSource.gate_preserves_containment_hook io catching throwing custody origin.registrar
    child owner origin.directory origin.name origin.ready origin.group registration origin.before origin.atCall origin.trace
    origin.followed origin.observed
  have callbackFrames := retained_callbacks_prefix_frames io partialIO owned callbacks owner
  refine ⟨?_, ?_, callbackFrames⟩
  · dsimp only [Guard.Registration.Registration.ClientProperty] at clientOriginal ⊢
    simpa only [clientOriginal, origin.clientEq] using separate
  · dsimp only [Guard.Registration.Registration.ContainmentHook] at hookOriginal ⊢
    intro error
    simpa only [hookOriginal, origin.hookEq] using hookFrames error

inductive Writer (io : MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (hook : Guard.Registration.Error → IO Unit) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) : Type → Type where
  | activate : Writer io client hook owner child Unit
  | guarded (registration : Guard.Registration.Registration)
      (origin : Nonempty (GateOrigin io client hook owner child registration)) : Writer io client hook owner child Unit
  | clear : Writer io client hook owner child Unit
  | contain : Writer io client hook owner child Unit

def Writer.invoke (io : MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (hook : Guard.Registration.Error → IO Unit) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) : Writer io client hook owner child α → Std.AtomicT ContainmentEffects.Target IO α
  | .activate => set (ContainmentEffects.Target.local child owner.resources.rootExitObserved)
  | .guarded registration _ => set (ContainmentEffects.Target.guarded registration owner.resources.observeRootExit owner.resources.rootReaped)
  | .clear => set ContainmentEffects.Target.inactive
  | .contain => ContainmentEffects.body

theorem writer_prefix_preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (owned : List Fd) (callbacks : CallbackControl io partialIO owned)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (separate : client.descriptor ∉ owned)
    (hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (writer : Writer io client hook owner child α) (before after : ResourceState × ContainmentEffects.Target)
    (initial : BorrowedTarget io partialIO owned before.2)
    (execution : prefixMemory.atomic.progress (writer.invoke io client hook owner child) before after) :
    BorrowedTarget io partialIO owned after.2 := by
  cases writer with
  | activate =>
    rcases prefixMemory.set_value execution with same | changed
    · exact same ▸ initial
    · rw [changed]; trivial
  | clear =>
    rcases prefixMemory.set_value execution with same | changed
    · exact same ▸ initial
    · rw [changed]; trivial
  | guarded registration origin =>
    obtain ⟨origin⟩ := origin
    rcases prefixMemory.set_value execution with same | changed
    · exact same ▸ initial
    · rw [changed]
      exact gate_origin_borrows io partialIO catching throwing custody owned callbacks client hook separate hookFrames owner child registration origin
  | contain =>
    rcases body_prefix_clears_or_preserves io partialIO memory prefixMemory before after execution with same | cleared
    · exact same ▸ initial
    · rw [cleared]; trivial

theorem source_execution_preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ContainmentEffects.Target IO) memory.atomic)
    (prefixCatch : PrefixCatchBoundary (Std.AtomicT ContainmentEffects.Target IO) memory.atomic prefixMemory.atomic exceptions)
    (owned : List Fd) (callbacks : CallbackControl io partialIO owned)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (separate : client.descriptor ∉ owned)
    (hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (before after : ResourceState × ContainmentEffects.Target)
    (initial : BorrowedTarget io partialIO owned before.2)
    (execution : SourceHistory.SourceExecution memory.atomic exceptions prefixMemory.atomic
      (Writer.invoke io client hook owner child) (fun _ _ => True) before after) :
    BorrowedTarget io partialIO owned after.2 := by
  have preserves : ∀ {α} (writer : Writer io client hook owner child α) first last,
      BorrowedTarget io partialIO owned first.2 →
      prefixMemory.atomic.progress (writer.invoke io client hook owner child) first last →
      BorrowedTarget io partialIO owned last.2 :=
    fun writer first last => writer_prefix_preserves io partialIO catching throwing custody memory prefixMemory owned callbacks client hook
      separate hookFrames owner child writer first last
  exact execution.preserves memory.atomic exceptions prefixMemory.atomic (Writer.invoke io client hook owner child)
    (fun _ _ => True) (fun _ value => BorrowedTarget io partialIO owned value)
    (fun writer first last value known ran => preserves writer first last known (prefixMemory.atomic.returned ran))
    (fun writer first last error known failed => preserves writer first last known (prefixCatch.failed failed))
    preserves (fun _ _ _ known _ => known) before after initial

structure SourceControl (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ContainmentEffects.Target IO) memory.atomic)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) where
  scope : SourceHistory.MutexSourceScope ContainmentEffects.Target ResourceState (Writer io client hook owner child)
    (Writer.invoke io client hook owner child)
  native : SourceHistory.SourcePrefixBoundary ContainmentEffects.Target ResourceState (Writer io client hook owner child)
    io memory exceptions prefixMemory.atomic (Writer.invoke io client hook owner child) (fun _ _ => True) scope
  covered : owner.ContainmentCell (fun mutex => ∀ allocationBefore initialized current value,
    io.execute (liftM (Std.Mutex.new ContainmentEffects.Target.inactive)) allocationBefore mutex initialized →
    memory.contents mutex current value → scope.covers mutex initialized current)

theorem initialized_target_borrows (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ContainmentEffects.Target IO) memory.atomic)
    (prefixCatch : PrefixCatchBoundary (Std.AtomicT ContainmentEffects.Target IO) memory.atomic prefixMemory.atomic exceptions)
    (owned : List Fd) (callbacks : CallbackControl io partialIO owned)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (separate : client.descriptor ∉ owned)
    (hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : SourceControl io partialIO memory prefixMemory exceptions client hook owner child)
    (spawnedAt publishedAt : ResourceState) (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.ContainmentCell (fun mutex => ∀ current value, memory.contents mutex current value → BorrowedTarget io partialIO owned value) := by
  obtain ⟨allocationBefore, allocatedAt, allocated⟩ := initialized.2.2.2.2.2.2.2.2.2.2.1
  intro current value contents
  exact source_execution_preserves io partialIO catching throwing custody memory prefixMemory exceptions prefixCatch owned callbacks client hook
    separate hookFrames owner child (allocatedAt, .inactive) (current, value) trivial
    (source.native.observed allocated (source.covered allocationBefore allocatedAt current value allocated contents) contents)

theorem containment_callback_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io) (owned : List Fd)
    (targets : MemoryResources.PrefixControl io partialIO ContainmentEffects.Target owned)
    (exceptions : ExceptionBoundary (Std.AtomicT ContainmentEffects.Target IO) targets.memory.atomic)
    (prefixCatch : PrefixCatchBoundary (Std.AtomicT ContainmentEffects.Target IO) targets.memory.atomic targets.prefixMemory.atomic exceptions)
    (callbacks : CallbackControl io partialIO owned)
    (guards : RegistrationPrefixResources.Control io partialIO owned) (signals : SignalFrames io partialIO owned)
    (client : Guard.Client.Client) (hook : Guard.Registration.Error → IO Unit)
    (separate : client.descriptor ∉ owned)
    (hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : SourceControl io partialIO targets.memory targets.prefixMemory exceptions client hook owner child)
    (spawnedAt publishedAt : ResourceState) (initialized : owner.InitializedCells io child spawnedAt publishedAt) :
    owner.ContainmentAction (partialIO.Frames (ResourceAdvance owned)) := by
  have borrowed := initialized_target_borrows io partialIO catching throwing custody targets.memory targets.prefixMemory exceptions prefixCatch
    owned callbacks client hook separate hookFrames owner child source spawnedAt publishedAt initialized
  intro before after progressed
  exact contain_borrowed_prefix_frame io partialIO targets.memory targets.prefixMemory callbacks.roots.memory callbacks.roots.prefixMemory
    owned callbacks.roots.mutexFrames targets.mutexFrames guards signals _ before after
    (fun first value _ contents => borrowed first value contents) progressed

structure Control (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) where
  catching : CatchBoundary IO io
  throwing : ChannelEpoch.ThrowBoundary io
  custody : Memory.Boundary Model.GuardedGroup.State ResourceState io
  targets : MemoryResources.PrefixControl io partialIO ContainmentEffects.Target owned
  exceptions : ExceptionBoundary (Std.AtomicT ContainmentEffects.Target IO) targets.memory.atomic
  prefixCatch : PrefixCatchBoundary (Std.AtomicT ContainmentEffects.Target IO) targets.memory.atomic targets.prefixMemory.atomic exceptions
  callbacks : CallbackControl io partialIO owned
  guards : RegistrationPrefixResources.Control io partialIO owned
  signals : SignalFrames io partialIO owned
  client : Guard.Client.Client
  hook : Guard.Registration.Error → IO Unit
  separate : client.descriptor ∉ owned
  hookFrames : ∀ error, partialIO.Frames (ResourceAdvance owned) (hook error)
  source : SourceControl io partialIO targets.memory targets.prefixMemory exceptions client hook owner child
  spawnedAt : ResourceState
  publishedAt : ResourceState
  initialized : owner.InitializedCells io child spawnedAt publishedAt

theorem Control.frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (control : Control io partialIO owned owner child) : owner.ContainmentAction (partialIO.Frames (ResourceAdvance owned)) :=
  containment_callback_prefix_frame io partialIO control.catching control.throwing control.custody owned control.targets
    control.exceptions control.prefixCatch control.callbacks control.guards control.signals control.client control.hook control.separate
    control.hookFrames owner child control.source control.spawnedAt control.publishedAt control.initialized

structure ExternalCallbacks (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (sink : Option Sink) (endAction : Option (IO Unit)) : Prop where
  sink : ∀ callback, sink = some callback → ∀ bytes, partialIO.Frames (ResourceAdvance owned) (callback bytes)
  ending : ∀ callback, endAction = some callback → partialIO.Frames (ResourceAdvance owned) callback

theorem callbacksFromSource (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (control : Control io partialIO owned owner child)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (external : ExternalCallbacks io partialIO owned sink endAction)
    (same : owner.ContainmentAction (fun action => contain = action)) :
    CallbackPrefixBoundary io partialIO owned sink endAction contain := {
  sink := external.sink
  ending := external.ending
  contain := same ▸ control.frame io partialIO owned owner child
}

theorem workerStartControl (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (scheduler : TaskEffects.StartBoundary base io partialIO)
    (owned : List Fd) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (control : Control io partialIO owned owner child) (stream : OutputStream)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (external : ExternalCallbacks io partialIO owned sink endAction)
    (same : owner.ContainmentAction (fun action => contain = action))
    (administrative : ∀ before after, scheduler.administrative before after → ResourceAdvance owned before after)
    (native : PumpPrefixBoundary io partialIO owned)
    (destination : IO.Ref (Option (PumpEffects.Worker stream)))
    (publication : ∀ value before after, io.execute (destination.set value) before () after → ResourceAdvance owned before after) :
    WorkerStartControl base io partialIO scheduler owned stream sink endAction contain destination := {
  administrative
  native
  callbacks := callbacksFromSource io partialIO owned owner child control sink endAction contain external same
  publication
}

structure PumpPrimitives (names : ResourceNames) (io : MonadSemantics IO ResourceState) : Prop where
  read : ∀ {source log before after result},
    io.execute (handleReadSome source (UInt32.ofNat pumpChunkBytes)) before result after →
      PumpReadNativeStep names log before (.read source) result after
  sync : ∀ {log before after result}, io.execute (fsync log) before result after → PumpNativeStep names before (.sync log) result after
  close : ∀ {log before after result}, io.execute (ProcessGuard.Posix.close log) before result after → PumpNativeStep names before (.close log) result after

theorem pumpBoundaryFromSource (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (control : Control io partialIO [] owner child)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (external : ∀ log, ExternalCallbacks io partialIO [log] sink endAction)
    (same : owner.ContainmentAction (fun action => contain = action))
    (native : PumpPrimitives names io)
    (frames : ∀ log, PumpPrefixBoundary io partialIO [log]) : PumpBoundary names io sink endAction contain := by
  have callbackFrames : ∀ log, CallbackPrefixBoundary io partialIO [log] sink endAction (pure ()) :=
    fun log => ⟨(external log).sink, (external log).ending,
      PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl [log]) ()⟩
  exact {
    read := native.read
    write := fun {owned log bytes before after result} ran =>
      write_all_prefix_frame io partialIO runtime [owned] (frames owned) log bytes before after (partialIO.returned ran)
    sinkFrame := fun {log bytes before after result} ran =>
      pump_read_prefix_frame io partialIO runtime exceptions catching [log] (frames log) sink endAction (pure ())
        (callbackFrames log) (.sink bytes) before after (partialIO.returned ran)
    endFrame := fun {log before after result} ran =>
      pump_read_prefix_frame io partialIO runtime exceptions catching [log] (frames log) sink endAction (pure ())
        (callbackFrames log) .endCallback before after (partialIO.returned ran)
    sync := native.sync
    close := native.close
    containFrame := fun {before after result} ran =>
      PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans []) contain _
        (same ▸ control.frame io partialIO [] owner child)
        (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl []) ()) before after (partialIO.returned ran)
  }

theorem workerLaunchResources (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (tasks : TaskEffects.Boundary base io) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd) (lease : Nat)
    (control : Control io partialIO [] owner child)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (external : ∀ log, ExternalCallbacks io partialIO [log] sink endAction)
    (same : owner.ContainmentAction (fun action => contain = action))
    (native : PumpPrimitives names io) (frames : ∀ log, PumpPrefixBoundary io partialIO [log])
    (transfer : ∀ task initial before,
      tasks.origin task (runPump child stream log sink endAction contain) initial →
      initial.descriptors log = some lease →
      tasks.begins task (runPump child stream log sink endAction contain) initial before → before.descriptors log = some lease)
    (join : ∀ (task : Task (Except IO.Error (Except Error (PumpEffects.Success stream)))) before after,
      tasks.finishes task before after → ResourceAdvance [] before after) :
    Process.CompletionSource.WorkerLaunchResources names base io tasks child stream log lease sink endAction contain := {
  native := pumpBoundaryFromSource names io partialIO runtime exceptions catching owner child control sink endAction contain external same native frames
  transfer
  join
}

theorem first_start_frames_from_callbacks (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (scheduler : TaskEffects.StartBoundary base io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (workersAt : ResourceState)
    (controls : owner.PumpCell .stderr (fun log _ => Nonempty (Control io partialIO [log] owner child)))
    (native : owner.PumpCell .stderr (fun log _ => PumpPrefixBoundary io partialIO [log]))
    (administrative : owner.PumpCell .stderr (fun log _ =>
      ∀ before after, scheduler.administrative before after → ResourceAdvance [log] before after))
    (publication : owner.PumpCell .stderr (fun log _ => owner.PumpCell .stdout (fun _ destination =>
      ∀ value before after, io.execute (destination.set value) before () after → ResourceAdvance [log] before after)))
    (external : owner.PumpCell .stderr (fun log _ => owner.PumpCell .stdout (fun stdout destination =>
      ∀ sink endAction contain atCall worker,
        io.execute (PumpEffects.startPublished child .stdout stdout sink endAction contain destination) workersAt worker atCall →
        ExternalCallbacks io partialIO [log] sink endAction)))
    (source : owner.PumpCell .stdout (fun log destination => ∀ sink endAction contain atCall worker,
      io.execute (PumpEffects.startPublished child .stdout log sink endAction contain destination) workersAt worker atCall →
      owner.ContainmentAction (fun action => contain = action))) :
    WorkerReferenceSource.FirstStartFrames base io partialIO scheduler owner child workersAt := by
  obtain ⟨control⟩ := controls
  intro sink endAction contain atCall worker started
  exact workerStartControl base io partialIO scheduler _ owner child control .stdout sink endAction contain
    (external sink endAction contain atCall worker started) (source sink endAction contain atCall worker started)
    administrative native _ publication

theorem local_worker_source_from_callbacks
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (stream : OutputStream)
    (worker : PumpEffects.Worker stream) (before after : ResourceState)
    (controls : owner.PumpCell stream (fun log _ => ∀ owned, log ∉ owned → Nonempty (Control io partialIO owned owner child)))
    (native : PumpPrimitives names io) (nativeFrames : ∀ owned, PumpPrefixBoundary io partialIO owned)
    (administrative : ∀ owned first last, scheduler.administrative first last → ResourceAdvance owned first last)
    (publication : owner.PumpCell stream (fun _ destination => ∀ owned value first last,
      io.execute (destination.set value) first () last → ResourceAdvance owned first last))
    (external : owner.PumpCell stream (fun log destination => ∀ sink endAction contain,
      io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
        ∀ owned, ExternalCallbacks io partialIO owned sink endAction))
    (source : owner.PumpCell stream (fun log destination => ∀ sink endAction contain,
      io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
        owner.ContainmentAction (fun action => contain = action)))
    (transfer : ∀ log sink endAction contain lease task initial startedAt,
      tasks.origin task (runPump child stream log sink endAction contain) initial →
      initial.descriptors log = some lease →
      tasks.begins task (runPump child stream log sink endAction contain) initial startedAt →
        startedAt.descriptors log = some lease)
    (join : ∀ (task : Task (Except IO.Error (Except Error (PumpEffects.Success stream)))) first last,
      tasks.finishes task first last → ResourceAdvance [] first last) :
    LocalControlSource.WorkerSource names base io partialIO scheduler tasks owner child stream worker before after := by
  cases stream
  all_goals
    intro sink endAction contain lease started
    have same := source sink endAction contain started
    obtain ⟨emptyControl⟩ := controls [] (by simp)
    refine ⟨⟨workerLaunchResources names base io partialIO runtime exceptions catching tasks owner child _ _ lease
      emptyControl sink endAction contain (fun log => external sink endAction contain started [log]) same native
      (fun log => nativeFrames [log]) (transfer _ sink endAction contain lease) join⟩, ?_⟩
    intro owned separate
    obtain ⟨control⟩ := controls owned separate
    exact workerStartControl base io partialIO scheduler owned owner child control _ sink endAction contain
      (external sink endAction contain started owned) same (administrative owned) (nativeFrames owned) _ (publication owned)

def referenceSourceFromCallbacks
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (tasks : TaskEffects.Boundary base io) (stream : OutputStream)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (log : Fd)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) (workersAt : ResourceState)
    (scope : WorkerReferenceSource.Scope ResourceState stream destination)
    (stores : WorkerReferenceSource.NativeStores io partialIO memory child log destination scope)
    (covered : ∀ allocationBefore initialized current worker,
      io.execute (IO.mkRef (none : Option (PumpEffects.Worker stream))) allocationBefore destination initialized →
      memory.contents destination current (some worker) → scope.covers initialized current)
    (caller : ∀ sink endAction contain worker
      (publication : WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker),
      WorkerReferenceSource.StartContext io owner child stream workersAt publication.before)
    (callbacks : ∀ sink endAction contain worker,
      WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker →
      owner.ContainmentAction (fun action => contain = action))
    (control : Control io partialIO [] owner child)
    (external : ∀ sink endAction contain worker,
      WorkerReferenceSource.Publication io partialIO child stream log sink endAction contain destination worker →
      ∀ owned, ExternalCallbacks io partialIO [owned] sink endAction)
    (native : PumpPrimitives names io) (frames : ∀ owned, PumpPrefixBoundary io partialIO [owned])
    (transfer : ∀ sink endAction contain lease task initial startedAt,
      tasks.origin task (runPump child stream log sink endAction contain) initial →
      initial.descriptors log = some lease →
      tasks.begins task (runPump child stream log sink endAction contain) initial startedAt → startedAt.descriptors log = some lease)
    (join : ∀ (task : Task (Except IO.Error (Except Error (PumpEffects.Success stream)))) first last,
      tasks.finishes task first last → ResourceAdvance [] first last) :
    WorkerReferenceSource.ReferenceSource names base io partialIO tasks memory owner child log destination workersAt := {
  scope
  native := stores
  covered
  caller
  resources := fun sink endAction contain worker publication lease =>
    ⟨workerLaunchResources names base io partialIO runtime exceptions catching tasks owner child stream log lease control
      sink endAction contain (external sink endAction contain worker publication)
      (callbacks sink endAction contain worker publication) native frames (transfer sink endAction contain lease) join⟩
}

end Process.ContainmentCallbackSource
