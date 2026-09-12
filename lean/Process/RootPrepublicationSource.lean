module

public import Process.RootReapingSource
public import Process.SourceHistory
public import Process.GatePrefixSource
public import Process.InvocationTreeSource
public import Process.SessionDuplex
import all Process.RootAdmissionSource
import all Process.RootReapingSource
import all Process.Managed
import all Process.SourceHistory

public section

namespace Process.RootPrepublicationSource

open Process.Effect Process.Managed Process.Settlement Process.RootAdmissionSource Process.SourceHistory

inductive Operation : Type → Type where
  | signal : Operation Unit

def invoke (child : IO.Process.Child PipedConfig) : Operation α → Std.AtomicT (Option RootEffects.Observation) IO α
  | .signal => Writer.invoke child .localSignal

/-- Events outside the private root critical sections. Native waits by other
callers and automatic SIGCHLD reaping are explicit environment restrictions. -/
structure Interference (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (identity : Nat) (before after : ResourceState) : Prop where
  ordered : journal.ordered before after
  wait : ∀ event ∈ (journal.events after).drop (journal.events before).length,
    event.cause = .wait → event.identity ≠ identity
  disposition : ∀ event ∈ (journal.events after).drop (journal.events before).length,
    event.cause = .automaticDisposition → event.identity ≠ identity

theorem interference_retains_identity (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (pid : UInt32) (identity : Nat) (before after : ResourceState)
    (original : RootCacheInvariant pid identity before none)
    (activity : Interference journal identity before after) : RootCacheInvariant pid identity after none := by
  apply RootReapingSource.interval_retains_original_identity ResourceState.kernel journal pid identity before after
    activity.ordered ?_ original.1 original.2
  intro event member
  cases cause : event.cause with
  | wait => exact activity.wait event member cause
  | automaticDisposition => exact activity.disposition event member cause

theorem signal_prefix_keeps_cell (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (child : IO.Process.Child PipedConfig) (before after : ResourceState × Option RootEffects.Observation)
    (progressed : prefixMemory.atomic.progress (invoke child .signal) before after) : after.2 = before.2 := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, cached, read, continued⟩
  · exact congrArg Prod.snd (prefixMemory.get_inv reading)
  · obtain ⟨_, unchanged⟩ := memory.get_inv read
    cases unchanged
    exact prefixMemory.lift_value continued

theorem source_history_retains_unreaped_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (child : IO.Process.Child PipedConfig)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (before after : ResourceState) (value : Option RootEffects.Observation)
    (original : RootCacheInvariant child.pid (names.child child) before none)
    (history : SourceExecution memory.atomic exceptions prefixMemory.atomic (invoke child)
      (Interference journal (names.child child)) (before, none) (after, value)) :
    value = none ∧ RootCacheInvariant child.pid (names.child child) after none := by
  have step : ∀ first last,
      first.2 = none ∧ RootCacheInvariant child.pid (names.child child) first.1 none →
      prefixMemory.atomic.progress (invoke child .signal) first last →
      last.2 = none ∧ RootCacheInvariant child.pid (names.child child) last.1 none := by
    intro first last initial progressed
    have kept := signal_prefix_keeps_cell io partialIO memory prefixMemory child first last progressed
    have valid : RootCacheInvariant child.pid (names.child child) first.1 first.2 := by
      rw [initial.1]; exact initial.2
    have retained := local_writer_prefix_preserves names io partialIO memory prefixMemory child signal first last valid progressed
    have empty := kept.trans initial.1
    exact ⟨empty, by simpa only [empty] using retained⟩
  apply history.preserves memory.atomic exceptions prefixMemory.atomic (invoke child)
    (Interference journal (names.child child))
    (fun world value => value = none ∧ RootCacheInvariant child.pid (names.child child) world none)
    ?_ ?_ ?_ ?_ _ _ ⟨rfl, original⟩
  · intro α operation first last result initial returned
    cases operation
    exact step first last initial (prefixMemory.atomic.returned returned)
  · intro α operation first last error initial failed
    cases operation
    exact step first last initial (catching.failed failed)
  · intro α operation first last initial progressed
    cases operation
    exact step first last initial progressed
  · intro first last value initial activity
    exact ⟨initial.1, interference_retains_identity journal child.pid (names.child child) first last initial.2 activity⟩

/-- A finite cut inside one still-active invocation, identified independently
of the IO action's value. -/
structure ActiveCalls (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) where
  tree : InvocationTreeSource.Boundary io SessionDuplex.RawOperation
  active : {α : Type} → Nat → IO α → ResourceState → ResourceState → Prop
  progressed : ∀ {α : Type} {id : Nat} {action : IO α} {before current},
    active id action before current → partialIO.progress action before current

def PreparationPath (io : MonadSemantics IO ResourceState)
    (tree : InvocationTreeSource.Boundary io SessionDuplex.RawOperation)
    (registrar : Guard.Registration.Registrar) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (directory : ProcessGuard.Posix.Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid)
    (group : ProcessGuard.ProcessGroupId) (parent invocation : Nat) (before calledAt : ResourceState)
    (trace : List (Event GateEffects.Operation)) : Prop :=
  InvocationTreeSource.Path io tree (GateEffects.invoke registrar child owner name)
    (GateEffects.program directory name child.pid ready group) parent before trace (.prepare group) invocation calledAt

structure Preparation (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (calls : ActiveCalls io partialIO) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (anchor current : ResourceState) where
  registrar : Guard.Registration.Registrar
  directory : ProcessGuard.Posix.Fd
  name : String
  ready : ReadyEffects.Accepted directory name child.pid
  group : ProcessGuard.ProcessGroupId
  before : ResourceState
  calledAt : ResourceState
  trace : List (Event GateEffects.Operation)
  invoked : Invokes (GateEffects.program directory name child.pid ready group) trace (.prepare group)
  observed : Observes (fun first operation result last =>
    GateEffects.Invoked io registrar child owner name operation first result last) before trace calledAt
  invocation : Nat
  parentInvocation : Nat
  ancestry : PreparationPath io calls.tree registrar owner child directory name ready group
    parentInvocation invocation before calledAt trace
  atAnchor : calls.active invocation (registrar.prepare group) calledAt anchor
  atCurrent : calls.active invocation (registrar.prepare group) calledAt current

/-- Private-cell ancestry while the original prepare invocation is active.
The caller scope excludes the completed startup call and cleanup users that
require publication of the owner or handle. It states no reaping invariant. -/
structure CallerScope (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (calls : ActiveCalls io partialIO)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) where
  source : MutexSourceScope (Option RootEffects.Observation) ResourceState Operation (invoke child)
  covered : ∀ anchor current, Preparation io partialIO calls owner child anchor current →
    owner.RootControl (fun mutex _ => source.covers mutex anchor current)

/-- A same-cell journal slice at actual source cuts, including a current
critical section that has failed or has not returned. -/
structure NativeSince (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (child : IO.Process.Child PipedConfig)
    (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (scope : MutexSourceScope (Option RootEffects.Observation) ResourceState Operation (invoke child)) : Prop where
  observed : ∀ mutex before after initial,
    scope.covers mutex before after → memory.contents mutex before initial →
      ∃ final, memory.contents mutex after final ∧
        SourceExecution memory.atomic exceptions prefixMemory.atomic (invoke child)
          (Interference journal (names.child child)) (before, initial) (after, final)

theorem active_prepare_retains_original_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (calls : ActiveCalls io partialIO) (scope : CallerScope names io partialIO calls child owner)
    (native : NativeSince names io partialIO memory prefixMemory exceptions child journal scope.source)
    (before after : ResourceState) (source : Preparation io partialIO calls owner child before after)
    (initialized : owner.RootControl (fun mutex _ => memory.contents mutex before none))
    (original : RootCacheInvariant child.pid (names.child child) before none) :
    owner.RootControl (fun mutex _ => memory.contents mutex after none) ∧
      RootCacheInvariant child.pid (names.child child) after none := by
  obtain ⟨value, contents, history⟩ := native.observed _ before after none (scope.covered before after source) initialized
  obtain ⟨empty, retained⟩ := source_history_retains_unreaped_identity names io partialIO memory prefixMemory
    exceptions catching child signal journal before after value original history
  exact ⟨by simpa only [LaunchCleanupOwner.RootControl, empty] using contents, retained⟩

end Process.RootPrepublicationSource
