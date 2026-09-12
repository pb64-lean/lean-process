module

public import Process.StartupResources
public import Process.SourceHistory
import all Process.Managed
import all Process.Effect
import all Process.Settlement

public section

namespace Process.RootAdmissionSource

open Process.Effect Process.Managed Process.Settlement Process.SourceHistory

def Neutral (identity : Nat) (before after : ResourceState) : Prop :=
  ResourceAdvance [] before after ∧ after.kernel.rootReaped identity = before.kernel.rootReaped identity

theorem Neutral.refl (identity : Nat) (state : ResourceState) : Neutral identity state state :=
  ⟨ResourceAdvance.refl [] state, rfl⟩

theorem Neutral.trans (identity : Nat) (before middle after : ResourceState)
    (first : Neutral identity before middle) (last : Neutral identity middle after) : Neutral identity before after :=
  ⟨first.1.trans [] _ _ _ last.1, last.2.trans first.2⟩

structure HandlerFailures (io : MonadSemantics IO world) (exceptions : ExceptionBoundary IO io) : Prop where
  handler : ∀ {α : Type} {action : IO α} {handler : IO.Error → IO α} {before after error},
    exceptions.fails (tryCatch action handler) before error after →
      ∃ failedAt caught, exceptions.fails (handler caught) failedAt error after

structure AtomicFailures (io : MonadSemantics IO world) (exceptions : ExceptionBoundary IO io)
    (memory : Memory.Boundary cell world io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT cell IO) memory.atomic) : Prop where
  get : ∀ {before after error}, ¬ atomicExceptions.fails (get : Std.AtomicT cell IO cell) before error after
  set : ∀ {value : cell} {before after error},
    ¬ atomicExceptions.fails (set value : Std.AtomicT cell IO Unit) before error after
  lift : ∀ {α : Type} {action : IO α} {before after error},
    atomicExceptions.fails (liftM action) before error after → exceptions.fails action before.1 error after.1

theorem poll_checked_catches_failures (io : MonadSemantics IO world) (exceptions : ExceptionBoundary IO io)
    (handlers : HandlerFailures io exceptions) (child : IO.Process.Child config)
    (before after : world) (error : IO.Error) :
    ¬ exceptions.fails (RootEffects.pollChecked child) before error after := by
  intro failed
  rcases exceptions.bind_inv failed with interpreting | ⟨middle, checked, interpreted, returned⟩
  · rcases exceptions.bind_inv interpreting with polling | ⟨middle, result, polled, returned⟩
    · obtain ⟨failedAt, caught, failed⟩ := handlers.handler polling
      exact exceptions.pure_never failed
    · exact exceptions.pure_never returned
  · rcases checked with ⟨result, certificate⟩
    cases result with
    | error error => exact exceptions.pure_never returned
    | ok value => cases value <;> exact exceptions.pure_never returned

theorem startup_body_catches_failures (io : MonadSemantics IO world) (exceptions : ExceptionBoundary IO io)
    (handlers : HandlerFailures io exceptions)
    (memory : Memory.Boundary (Option RootEffects.Observation) world io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (native : AtomicFailures io exceptions memory atomicExceptions)
    (child : IO.Process.Child config) (before after : world × Option RootEffects.Observation) (error : IO.Error) :
    ¬ atomicExceptions.fails (RootEffects.pollCached (RootEffects.pollChecked child)) before error after := by
  intro failed
  rcases atomicExceptions.bind_inv failed with reading | ⟨middle, cached, read, continued⟩
  · exact native.get reading
  · cases cached with
    | some value => exact atomicExceptions.pure_never continued
    | none =>
      rcases atomicExceptions.bind_inv continued with polling | ⟨sampledAt, sampled, polled, continued⟩
      · exact poll_checked_catches_failures io exceptions handlers child _ _ error (native.lift polling)
      · cases sampled with
        | error error => exact atomicExceptions.pure_never continued
        | ok value => cases value with
          | none => exact atomicExceptions.pure_never continued
          | some observation =>
            rcases atomicExceptions.bind_inv continued with writing | ⟨writtenAt, ignored, written, returned⟩
            · exact native.set writing
            · exact atomicExceptions.pure_never returned

theorem local_signal_prefix_is_neutral (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (identity : Nat) (pid : UInt32)
    (signal : partialIO.Frames (Neutral identity) (ProcessGuard.Posix.signalProcess pid .kill))
    (cached : Option RootEffects.Observation) :
    partialIO.Frames (Neutral identity) (RootEffects.signalLocalChecked cached pid) := by
  apply PrefixSemantics.Frames.bind partialIO (Neutral identity) (Neutral.trans identity)
  · apply Program.interpret_frames io partialIO (Neutral identity) (Neutral.refl identity) (Neutral.trans identity)
    cases cached with
    | none => exact ⟨signal, fun _ => trivial⟩
    | some observation => trivial
  · intro ignored
    exact PrefixSemantics.Frames.pure partialIO (Neutral identity) (Neutral.refl identity) ()

inductive Writer : Type → Type where
  | startup : Writer (Except IO.Error (Option RootEffects.Observation))
  | localSignal : Writer Unit

def Writer.invoke (child : IO.Process.Child PipedConfig) : Writer α → Std.AtomicT (Option RootEffects.Observation) IO α
  | .startup => RootEffects.pollCached (RootEffects.pollChecked child)
  | .localSignal => do RootEffects.signalLocalChecked (← get) child.pid

theorem local_writer_prefix_preserves (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (child : IO.Process.Child PipedConfig)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootCacheInvariant child.pid (names.child child) before.1 before.2)
    (progressed : prefixMemory.atomic.progress (Writer.invoke child .localSignal) before after) :
    RootCacheInvariant child.pid (names.child child) after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, cached, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    have frame := local_signal_prefix_is_neutral io partialIO (names.child child) child.pid signal cached
      before.1 after.1 (prefixMemory.lift_inv continued)
    have kept := prefixMemory.lift_value continued
    rw [kept]
    exact initial.advance child.pid (names.child child) before.1 after.1 before.2 frame.1 (fun _ => frame.2)

theorem completed_writers_preserve_identity (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (rootNative : RootBoundary names io)
    (exceptions : ExceptionBoundary IO io) (handlers : HandlerFailures io exceptions)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic atomicExceptions)
    (faults : AtomicFailures io exceptions memory atomicExceptions)
    (child : IO.Process.Child PipedConfig)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (before after : ResourceState × Option RootEffects.Observation) (sections : List (SourceSection Writer))
    (history : SourceSections memory.atomic atomicExceptions (Writer.invoke child)
      (Neutral (names.child child)) before sections after)
    (initial : RootCacheInvariant child.pid (names.child child) before.1 before.2) :
    RootCacheInvariant child.pid (names.child child) after.1 after.2 := by
  apply SourceSections.preserves memory.atomic atomicExceptions (Writer.invoke child) (Neutral (names.child child))
    (fun world value => RootCacheInvariant child.pid (names.child child) world value) ?_ ?_ ?_ before after sections history initial
  · intro α operation first last result original executed
    cases operation with
    | startup =>
      exact (root_poll_cache_refines_reaping io memory child.pid (names.child child) (RootEffects.pollChecked child)
        (fun first last result original executed => by
          cases result with
          | error error => exact poll_sample_refines names io rootNative child child.pid (names.child child) rfl rfl first last _ original executed
          | ok value => cases value <;> exact poll_sample_refines names io rootNative child child.pid (names.child child) rfl rfl first last _ original executed) first last result original executed).1
    | localSignal =>
      exact local_writer_prefix_preserves names io partialIO memory prefixMemory child signal first last original
        (prefixMemory.atomic.returned executed)
  · intro α operation first last error original failed
    cases operation with
    | startup => exact False.elim (startup_body_catches_failures io exceptions handlers memory atomicExceptions faults
        child first last error failed)
    | localSignal =>
      exact local_writer_prefix_preserves names io partialIO memory prefixMemory child signal first last original
        (catching.failed failed)
  · intro first last cached original neutral
    exact original.advance child.pid (names.child child) first last cached neutral.1 (fun _ => neutral.2)

structure NativeSince (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (child : IO.Process.Child PipedConfig) (mutex : Std.Mutex (Option RootEffects.Observation))
    (anchor : ResourceState) where
  scope : MutexSourceScope (Option RootEffects.Observation) ResourceState Writer (Writer.invoke child)
  native : SourceMutexBoundary (Option RootEffects.Observation) ResourceState Writer io memory exceptions
    (Writer.invoke child) (Neutral (names.child child)) scope
  since : ∀ before acquired value,
    memory.enter mutex before acquired → memory.contents mutex acquired value →
    scope.covers mutex anchor acquired ∧ ∃ sections, native.journal mutex anchor sections acquired

theorem poll_none_leaves_empty (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option RootEffects.Observation) world io)
    (sample : IO (Except IO.Error (Option RootEffects.Observation)))
    (before after : world × Option RootEffects.Observation)
    (executed : memory.atomic.execute (RootEffects.pollCached sample) before (.ok none) after) : after.2 = none := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv executed
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some observation => cases (memory.atomic.pure_inv continued).1
  | none =>
    obtain ⟨sampledAt, sampled, sampledIO, continued⟩ := memory.atomic.bind_inv continued
    have kept := (memory.lift_inv sampledIO).1
    cases sampled with
    | error error => cases (memory.atomic.pure_inv continued).1
    | ok sampled => cases sampled with
      | none =>
        cases (memory.atomic.pure_inv continued).2
        exact kept.trans same.symm
      | some observation =>
        obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
        cases (memory.atomic.pure_inv returned).1

theorem startup_poll_none_retains_original_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (rootNative : RootBoundary names io)
    (exceptions : ExceptionBoundary IO io) (handlers : HandlerFailures io exceptions)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic atomicExceptions)
    (faults : AtomicFailures io exceptions memory atomicExceptions) (child : IO.Process.Child PipedConfig)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (mutex : Std.Mutex (Option RootEffects.Observation)) (anchor before after : ResourceState)
    (source : NativeSince names io memory atomicExceptions child mutex anchor)
    (initialized : memory.contents mutex anchor none)
    (original : RootCacheInvariant child.pid (names.child child) anchor none)
    (departing : ∀ first last, memory.leave mutex first last → Neutral (names.child child) first last)
    (executed : io.execute (mutex.atomically (RootEffects.pollCached (RootEffects.pollChecked child)))
      before (.ok none) after) :
    after.kernel.currentPid child.pid = some (names.child child) ∧ after.kernel.rootReaped (names.child child) = false := by
  obtain ⟨first, last, initial, final, entered, left, initialContents, finalContents, ran⟩ := memory.lock_inv executed
  obtain ⟨_, sections, journal⟩ := source.since before first initial entered initialContents
  have history := source.native.ordered journal initialized initialContents
  have acquired := completed_writers_preserve_identity names io partialIO rootNative exceptions handlers memory prefixMemory
    atomicExceptions catching faults child signal (anchor, none) (first, initial) sections history original
  have finalKnown := (root_poll_cache_refines_reaping io memory child.pid (names.child child) (RootEffects.pollChecked child)
    (fun first last result original executed => by
      cases result with
      | error error => exact poll_sample_refines names io rootNative child child.pid (names.child child) rfl rfl first last _ original executed
      | ok value => cases value <;> exact poll_sample_refines names io rootNative child child.pid (names.child child) rfl rfl first last _ original executed) (first, initial) (last, final) (.ok none) acquired ran).1
  have empty := poll_none_leaves_empty io memory _ (first, initial) (last, final) ran
  dsimp only at empty finalKnown
  rw [empty] at finalKnown
  have frame := departing last after left
  exact finalKnown.advance child.pid (names.child child) last after none frame.1 (fun _ => frame.2)

theorem launched_poll_none_retains_spawned_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (rootNative : RootBoundary names io)
    (exceptions : ExceptionBoundary IO io) (handlers : HandlerFailures io exceptions)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      roots.atomic prefixRoots.atomic atomicExceptions)
    (faults : AtomicFailures io exceptions roots atomicExceptions)
    (allocation : Memory.AllocationBoundary (Option RootEffects.Observation) ResourceState io roots)
    (spawn : LaunchResources.SpawnIdentityBoundary names io) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig)
    (creation : owner.RootControl (fun mutex _ => LaunchResources.RootAllocationFrames io roots mutex))
    (publication : owner.RootControl (fun mutex _ => LaunchResources.RootPublicationBoundary io memory roots mutex (names.child child)))
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (birthBefore spawnedAt anchor before after : ResourceState)
    (born : owner.BeforeSpawn io child birthBefore spawnedAt)
    (published : owner.BeforeWorkers io child spawnedAt anchor)
    (source : owner.RootControl (fun mutex _ => Nonempty (NativeSince names io roots atomicExceptions child mutex anchor)))
    (departing : owner.RootControl (fun mutex _ => ∀ first last, roots.leave mutex first last → Neutral (names.child child) first last))
    (polled : owner.RootControl (fun mutex _ => io.execute
      (mutex.atomically (RootEffects.pollCached (RootEffects.pollChecked child))) before (.ok none) after)) :
    after.kernel.currentPid child.pid = some (names.child child) ∧ after.kernel.rootReaped (names.child child) = false := by
  have initial := LaunchResources.before_spawn_initializes_root_authority names io roots allocation spawn owner creation
    child birthBefore spawnedAt born
  have anchored := LaunchResources.before_workers_retains_root_authority names io memory roots owner child publication
    spawnedAt anchor initial published
  obtain ⟨source⟩ := source
  exact startup_poll_none_retains_original_identity names io partialIO rootNative exceptions handlers roots prefixRoots
    atomicExceptions catching faults child signal _ anchor before after source anchored.1 anchored.2 departing polled

end Process.RootAdmissionSource
