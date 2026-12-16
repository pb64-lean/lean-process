module

public import Process.RootCacheSource
public import Process.SourceHistory
import all Process.Managed
import all Process.Settlement
import all Process.CompletionSource

public section

namespace Process.CompletionRootSource

open Process.Effect Process.Managed Process.Settlement

def Known (pid : UInt32) (identity : Nat) (state : ResourceState) (root : RootEffects.Observation) : Prop :=
  root.pid = pid ∧ state.kernel.rootReaped identity = true

def StateKnown (pid : UInt32) (identity : Nat) (world : ResourceState) : OperationState → Prop
  | .live | .terminal _ => True
  | .exited root _ => Known pid identity world root

/-- Reaping is permanent for a process identity, including during concurrent IO. -/
structure ReapingBoundary (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) : Prop where
  progress : ∀ {α : Type} (action : IO α) before after identity,
    partialIO.progress action before after → before.kernel.rootReaped identity = true →
    after.kernel.rootReaped identity = true

theorem Known.advance (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (native : ReapingBoundary io partialIO) {α : Type} (action : IO α)
    (pid : UInt32) (identity : Nat) (root : RootEffects.Observation) (before after : ResourceState)
    (known : Known pid identity before root) (execution : partialIO.progress action before after) :
    Known pid identity after root := ⟨known.1, native.progress action before after identity execution known.2⟩

private theorem lifted_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) {α : Type} (action : IO α)
    (pid : UInt32) (identity : Nat) (before after : ResourceState × OperationState)
    (initial : StateKnown pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (liftM action) before after) :
    StateKnown pid identity after.1 after.2 := by
  rw [prefixMemory.lift_value execution]
  cases state : before.2 with
  | live => trivial
  | terminal result => trivial
  | exited root retained =>
    exact (show Known pid identity before.1 root from by simpa only [state, StateKnown] using initial).advance
      io partialIO native action pid identity root before.1 after.1 (prefixMemory.lift_inv execution)

private theorem set_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (before after : ResourceState × OperationState) (value : OperationState)
    (initial : StateKnown pid identity before.1 before.2) (next : StateKnown pid identity before.1 value)
    (execution : prefixMemory.atomic.progress (set value) before after) :
    StateKnown pid identity after.1 after.2 := by
  rw [prefixMemory.set_inv execution]
  rcases prefixMemory.set_value execution with same | written
  · exact same ▸ initial
  · exact written ▸ next

def FinishProgress (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary OperationState ResourceState io) (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (root : RootEffects.Observation) (retained : Option Error)
    (before after : ResourceState × OperationState) : Prop :=
  prefixMemory.atomic.progress (handle.finishAndPublish root retained) before after

theorem finish_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (root : RootEffects.Observation) (retained : Option Error) (before after : ResourceState × OperationState)
    (initial : StateKnown pid identity before.1 before.2) (known : Known pid identity before.1 root)
    (execution : FinishProgress io memory partialIO prefixMemory handle root retained before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with finishing | ⟨finishedAt, outcome, finishedLift, continued⟩
  · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial finishing
  · obtain ⟨same, finished⟩ := memory.lift_inv finishedLift
    have current := lifted_preserves io memory partialIO prefixMemory native _ pid identity before finishedAt initial
      (prefixMemory.atomic.returned finishedLift)
    have rootKnown := known.advance io partialIO native _ pid identity root before.1 finishedAt.1
      (partialIO.returned finished)
    cases outcome with
    | retry error retained =>
      rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, ignored, stored, returned⟩
      · exact set_preserves io memory partialIO prefixMemory pid identity finishedAt after (.exited root retained)
          current rootKnown publishing
      · have final := (prefixMemory.atomic.pure_inv returned).trans (memory.set_inv stored)
        rw [final]
        exact rootKnown
    | terminal result =>
      rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, ignored, stored, returned⟩
      · exact set_preserves io memory partialIO prefixMemory pid identity finishedAt after (.terminal result)
          current trivial publishing
      · have final := (prefixMemory.atomic.pure_inv returned).trans (memory.set_inv stored)
        rw [final]
        trivial

private theorem publish_finish_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (root : RootEffects.Observation) (before after : ResourceState × OperationState)
    (initial : StateKnown pid identity before.1 before.2) (known : Known pid identity before.1 root)
    (execution : prefixMemory.atomic.progress
      (do set (OperationState.exited root none); handle.finishAndPublish root none) before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with storing | ⟨storedAt, ignored, stored, continued⟩
  · exact set_preserves io memory partialIO prefixMemory pid identity before after (.exited root none) initial known storing
  · cases ignored
    have same := memory.set_inv stored
    exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root none storedAt after
      (by simpa only [same, StateKnown] using known) (by simpa only [same] using known) continued

def AwaitProgress (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary OperationState ResourceState io) (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (expected : RootEffects.Observation) (before after : ResourceState × OperationState) : Prop :=
  prefixMemory.atomic.progress (handle.awaitBody expected) before after

theorem await_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (expected : RootEffects.Observation)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after →
      Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : AwaitProgress io memory partialIO prefixMemory handle expected before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, state, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | exited root retained =>
      dsimp only at continued
      split at continued
      · exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root retained before after
          initial (by simpa only [← same, StateKnown] using initial) continued
      · exact prefixMemory.atomic.pure_inv continued ▸ initial
    | live =>
      rcases prefixMemory.atomic.bind_inv continued with readingCache | ⟨cachedAt, result, cached, continued⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial readingCache
      · have cachedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity before cachedAt initial
          (prefixMemory.atomic.returned cached)
        obtain ⟨_, cached⟩ := memory.lift_inv cached
        cases result with
        | error error =>
          rcases prefixMemory.atomic.bind_inv continued with marking | ⟨markedAt, ignored, marked, returned⟩
          · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity cachedAt after cachedKnown marking
          · have markedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity cachedAt markedAt cachedKnown
              (prefixMemory.atomic.returned marked)
            exact prefixMemory.atomic.pure_inv returned ▸ markedKnown
        | ok root =>
          dsimp only at continued
          split at continued
          · exact publish_finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root cachedAt after
              cachedKnown (cacheRefines before.1 cachedAt.1 root cached) continued
          · exact prefixMemory.atomic.pure_inv continued ▸ cachedKnown

def TryAwaitProgress (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary OperationState ResourceState io) (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (before after : ResourceState × OperationState) : Prop :=
  prefixMemory.atomic.progress handle.tryAwaitBody before after

private theorem mapped_prefix_preserves {α β : Type}
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (pid : UInt32) (identity : Nat) (action : Std.AtomicT OperationState IO α) (f : α → β)
    (before after : ResourceState × OperationState)
    (preserves : ∀ current, prefixMemory.atomic.progress action before current → StateKnown pid identity current.1 current.2)
    (execution : prefixMemory.atomic.progress (do pure (f (← action))) before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with running | ⟨returnedAt, result, ran, returned⟩
  · exact preserves after running
  · exact prefixMemory.atomic.pure_inv returned ▸ preserves returnedAt (prefixMemory.atomic.returned ran)

theorem try_await_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after →
      Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : TryAwaitProgress io memory partialIO prefixMemory handle before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, state, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | exited root retained =>
      apply mapped_prefix_preserves io memory partialIO prefixMemory pid identity _ _ before after ?_ continued
      intro current progressed
      exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root retained before current
        initial (by simpa only [← same, StateKnown] using initial) progressed
    | live =>
      rcases prefixMemory.atomic.bind_inv continued with waiting | ⟨waitedAt, result, waited, continued⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial waiting
      · have waitedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity before waitedAt initial
          (prefixMemory.atomic.returned waited)
        obtain ⟨_, waited⟩ := memory.lift_inv waited
        cases result with
        | error error =>
          rcases prefixMemory.atomic.bind_inv continued with marking | ⟨markedAt, ignored, marked, returned⟩
          · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity waitedAt after waitedKnown marking
          · have markedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity waitedAt markedAt waitedKnown
              (prefixMemory.atomic.returned marked)
            exact prefixMemory.atomic.pure_inv returned ▸ markedKnown
        | ok result =>
          cases result with
          | none => exact prefixMemory.atomic.pure_inv continued ▸ waitedKnown
          | some root =>
            have known := pollRefines before.1 waitedAt.1 root waited
            rcases prefixMemory.atomic.bind_inv continued with publishing | ⟨storedAt, ignored, stored, continued⟩
            · exact set_preserves io memory partialIO prefixMemory pid identity waitedAt after (.exited root none)
                waitedKnown known publishing
            · have sameState := memory.set_inv stored
              apply mapped_prefix_preserves io memory partialIO prefixMemory pid identity _ _ storedAt after ?_ continued
              intro current progressed
              exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root none storedAt current
                (by simpa only [sameState, StateKnown] using known) (by simpa only [sameState] using known) progressed

namespace Observer

inductive Operation : Type → Type where
  | read : Operation (Option (Except IO.Error RootEffects.Observation))
  | poll : Operation (Except IO.Error (Option RootEffects.Observation))
  | publish (value : Except IO.Error RootEffects.Observation) : Operation Unit

def invoke (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation))) :
    Operation α → IO α
  | .read => reference.get
  | .poll => handle.pollRoot
  | .publish value => reference.set (some value)

def program : Program Operation Unit :=
  .call .read fun previous =>
    if previous.isSome then .done ()
    else .call .poll fun observed =>
      match observed with
      | .error error => .call (.publish (.error error)) fun _ => .done ()
      | .ok none => .done ()
      | .ok (some root) => .call (.publish (.ok root)) fun _ => .done ()

def Progress (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (before after : ResourceState) : Prop :=
  partialIO.progress (Handle.observeRootExit handle.child handle.rootExitObserved reference) before after

theorem progress_has_source_steps (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (before after : ResourceState) (execution : Progress io partialIO handle reference before after) :
    Program.Prefix program io partialIO (invoke handle reference) before after := by
  rcases partialIO.bind_inv execution with reading | ⟨readAt, previous, read, continued⟩
  · exact .invoking [] .read before .here .nil reading
  · split at continued
    · have same := partialIO.pure_inv continued
      subst after
      exact .completed [⟨_, .read, previous⟩] () (.call (by simp_all only [↓reduceIte]; exact .done))
        (.cons read .nil)
    · rename_i empty
      rcases partialIO.bind_inv continued with polling | ⟨polledAt, result, polled, continued⟩
      · exact .invoking [⟨_, .read, previous⟩] .poll readAt
          (.step (by simp only [empty, Bool.false_eq_true, ↓reduceIte]; exact .here)) (.cons read .nil) polling
      · cases result with
        | error error =>
          exact .invoking [⟨_, .read, previous⟩, ⟨_, .poll, .error error⟩] (.publish (.error error)) polledAt
            (.step (by simp only [empty, Bool.false_eq_true, ↓reduceIte]; exact .step .here))
            (.cons read (.cons polled .nil)) continued
        | ok result =>
          cases result with
          | none =>
            have same := partialIO.pure_inv continued
            subst after
            exact .completed [⟨_, .read, previous⟩, ⟨_, .poll, .ok none⟩] ()
              (.call (by simp only [empty, Bool.false_eq_true, ↓reduceIte]; exact .call .done))
              (.cons read (.cons polled .nil))
          | some root =>
            exact .invoking [⟨_, .read, previous⟩, ⟨_, .poll, .ok (some root)⟩] (.publish (.ok root)) polledAt
              (.step (by simp only [empty, Bool.false_eq_true, ↓reduceIte]; exact .step .here))
              (.cons read (.cons polled .nil)) continued

def Operation.Publishes (root : RootEffects.Observation) : Operation α → Prop
  | .publish (.ok actual) => actual = root
  | _ => False

theorem publishing_requires_poll (io : MonadSemantics IO ResourceState) (handle : Handle)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation))) (root : RootEffects.Observation)
    (before after : ResourceState) (trace : List (Event Operation))
    (invoked : InvokesWhere (Operation.Publishes root) program trace)
    (observed : Observes (fun {α} first (operation : Operation α) result last =>
      io.execute (invoke handle reference operation) first result last) before trace after) :
    ∃ polledAt, handle.PollsRoot io polledAt root after := by
  cases invoked with
  | here impossible => cases impossible
  | step invoked =>
    cases observed with
    | cons read observed =>
      dsimp only at invoked
      split at invoked
      · cases invoked
      · cases invoked with
        | here impossible => cases impossible
        | step invoked =>
          cases observed with
          | cons polled observed =>
            dsimp only at invoked
            split at invoked
            · cases invoked with
              | here impossible => cases impossible
              | step impossible => cases impossible
            · cases invoked
            · cases invoked with
              | here same =>
                cases same
                cases observed
                exact ⟨_, polled⟩
              | step impossible => cases impossible

structure Publication (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (root : RootEffects.Observation) where
  before : ResourceState
  invokedAt : ResourceState
  storedAt : ResourceState
  trace : List (Event Operation)
  source : Progress io partialIO handle reference before storedAt
  invoked : InvokesWhere (Operation.Publishes root) program trace
  observed : Observes (fun {α} first (operation : Operation α) result last =>
    io.execute (invoke handle reference operation) first result last) before trace invokedAt
  stored : partialIO.progress (reference.set (some (.ok root))) invokedAt storedAt

structure SourceScope (handle : Handle)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation))) where
  covers : ResourceState → ResourceState → Prop

/-- Last-store provenance for a fresh private observation reference. -/
structure NativeStores (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (scope : SourceScope handle reference) : Prop where
  latest : ∀ {before allocatedAt current root},
    io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt →
    scope.covers allocatedAt current → memory.contents reference current (some (.ok root)) →
    ∃ publication : Publication io partialIO handle reference root,
      ResourceAdvance [] publication.invokedAt current

theorem reference_refines_reaping (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity : Nat)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (scope : SourceScope handle reference) (native : NativeStores io partialIO memory handle reference scope)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after →
      Known pid identity after observation)
    (before allocatedAt current : ResourceState) (root : RootEffects.Observation)
    (allocated : io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt)
    (covered : scope.covers allocatedAt current)
    (contents : memory.contents reference current (some (.ok root))) : Known pid identity current root := by
  obtain ⟨publication, ordered⟩ := native.latest allocated covered contents
  obtain ⟨polledAt, polled⟩ := publishing_requires_poll io handle reference root
    publication.before publication.invokedAt publication.trace publication.invoked publication.observed
  have known := pollRefines polledAt publication.invokedAt root polled
  exact ⟨known.1, ordered.kernel.reaped identity known.2⟩

structure Control (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation))) where
  scope : SourceScope handle reference
  native : NativeStores io partialIO memory handle reference scope
  covered : ∀ before allocatedAt current root,
    io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt →
    memory.contents reference current (some (.ok root)) → scope.covers allocatedAt current

theorem read_refines_reaping (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity : Nat)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (source : Control io partialIO memory handle reference)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after →
      Known pid identity after observation)
    (before allocatedAt readAt current : ResourceState) (root : RootEffects.Observation)
    (allocated : io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt)
    (read : io.execute reference.get readAt (some (.ok root)) current) : Known pid identity current root := by
  have contents := memory.get_inv read
  exact reference_refines_reaping io partialIO memory handle pid identity reference source.scope source.native pollRefines
    before allocatedAt current root allocated (source.covered before allocatedAt current root allocated contents) contents

def Permission (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation))) : IO Bool :=
  do pure (RootEffects.permitsRelease (← reference.get))

def Callbacks (handle : Handle) (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (property : IO Unit → IO Bool → Prop) : Prop :=
  property (Handle.observeRootExit handle.child handle.rootExitObserved reference) (Permission reference)

theorem permission_refines_reaping (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity : Nat)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (source : Control io partialIO memory handle reference)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after →
      Known pid identity after observation)
    (before allocatedAt readAt current : ResourceState)
    (allocated : io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt)
    (permitted : io.execute (Permission reference) readAt true current) : current.kernel.rootReaped identity = true := by
  obtain ⟨checkedAt, observed, read, returned⟩ := io.bind_inv permitted
  obtain ⟨positive, unchanged⟩ := io.pure_inv returned
  cases unchanged
  cases observed with
  | none => cases positive
  | some result =>
    cases result with
    | error error => cases positive
    | ok root =>
      exact (read_refines_reaping io partialIO memory handle pid identity reference source pollRefines
        before allocatedAt readAt current root allocated read).2

theorem callbacks_permission_refines_reaping (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity : Nat)
    (reference : IO.Ref (Option (Except IO.Error RootEffects.Observation)))
    (source : Control io partialIO memory handle reference)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after →
      Known pid identity after observation)
    (before allocatedAt : ResourceState)
    (allocated : io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt) :
    Callbacks handle reference (fun _ ready => ∀ readAt current,
      io.execute ready readAt true current → current.kernel.rootReaped identity = true) := by
  intro readAt current permitted
  exact permission_refines_reaping io partialIO memory handle pid identity reference source pollRefines
    before allocatedAt readAt current allocated permitted

end Observer

private theorem retain_failure_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (observed : Option (Except IO.Error RootEffects.Observation)) (error : Error)
    (before after : ResourceState × OperationState)
    (initial : StateKnown pid identity before.1 before.2)
    (known : ∀ root, observed = some (.ok root) → Known pid identity before.1 root)
    (execution : prefixMemory.atomic.progress (handle.retainTerminationFailure observed error) before after) :
    StateKnown pid identity after.1 after.2 := by
  cases observed with
  | none =>
    dsimp only [Handle.retainTerminationFailure] at execution
    split at execution
    · exact prefixMemory.atomic.pure_inv execution ▸ initial
    · rcases prefixMemory.atomic.bind_inv execution with marking | ⟨markedAt, _, marked, returned⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial marking
      · exact prefixMemory.atomic.pure_inv returned ▸ lifted_preserves io memory partialIO prefixMemory
          native _ pid identity before markedAt initial (prefixMemory.atomic.returned marked)
  | some observed =>
    cases observed with
    | error _ =>
      rcases prefixMemory.atomic.bind_inv execution with marking | ⟨markedAt, _, marked, returned⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial marking
      · exact prefixMemory.atomic.pure_inv returned ▸ lifted_preserves io memory partialIO prefixMemory
          native _ pid identity before markedAt initial (prefixMemory.atomic.returned marked)
    | ok root =>
      have known := known root rfl
      unfold Handle.retainTerminationFailure at execution
      dsimp only at execution
      split at execution
      · rcases prefixMemory.atomic.bind_inv execution with publishing | ⟨storedAt, _, stored, returned⟩
        · exact set_preserves io memory partialIO prefixMemory pid identity before after (.exited root none) initial known publishing
        · rw [prefixMemory.atomic.pure_inv returned, memory.set_inv stored]
          exact known
      · rcases prefixMemory.atomic.bind_inv execution with publishing | ⟨storedAt, _, stored, continued⟩
        · exact set_preserves io memory partialIO prefixMemory pid identity before after (.exited root (some error)) initial known publishing
        · have same := memory.set_inv stored
          exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root (some error) storedAt after
            (by simpa only [same, StateKnown] using known) (by simpa only [same] using known) continued

private theorem select_root_refines
    (io : MonadSemantics IO ResourceState) (handle : Handle) (P : ResourceState → RootEffects.Observation → Prop)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → P after observation)
    (observed : Option (Except IO.Error RootEffects.Observation)) (before after : ResourceState)
    (root : RootEffects.Observation)
    (known : ∀ root, observed = some (.ok root) → P before root)
    (execution : io.execute (handle.selectTerminationRoot observed) before (.ok root) after) :
    P after root := by
  cases observed with
  | none => exact cacheRefines before after root execution
  | some observed =>
    cases observed with
    | error error => cases (io.pure_inv execution).1
    | ok actual =>
      obtain ⟨same, unchanged⟩ := io.pure_inv execution
      cases same
      exact unchanged ▸ known root rfl

def TerminateProgress (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary OperationState ResourceState io) (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (before after : ResourceState × OperationState) : Prop :=
  prefixMemory.atomic.progress handle.terminateBody before after

theorem terminate_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : TerminateProgress io memory partialIO prefixMemory handle before after) :
    StateKnown pid identity after.1 after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with reading | ⟨readAt, state, read, continued⟩
  · exact prefixMemory.get_inv reading ▸ initial
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact prefixMemory.atomic.pure_inv continued ▸ initial
    | exited root retained =>
      exact finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root retained before after
        initial (by simpa only [← same, StateKnown] using initial) continued
    | live =>
      rcases prefixMemory.atomic.bind_inv continued with allocating | ⟨allocatedAt, reference, allocated, continued⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial allocating
      · have allocatedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity before allocatedAt initial
          (prefixMemory.atomic.returned allocated)
        obtain ⟨_, allocated⟩ := memory.lift_inv allocated
        rcases prefixMemory.atomic.bind_inv continued with stopping | ⟨stoppedAt, stopped, stoppedIO, continued⟩
        · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity allocatedAt after allocatedKnown stopping
        · have stoppedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity allocatedAt stoppedAt allocatedKnown
            (prefixMemory.atomic.returned stoppedIO)
          rcases prefixMemory.atomic.bind_inv continued with reading | ⟨observedAt, observed, read, continued⟩
          · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity stoppedAt after stoppedKnown reading
          · have observedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity stoppedAt observedAt stoppedKnown
              (prefixMemory.atomic.returned read)
            obtain ⟨_, read⟩ := memory.lift_inv read
            have sampled : ∀ root, observed = some (.ok root) → Known pid identity observedAt.1 root := by
              intro root same
              exact Observer.read_refines_reaping io partialIO references handle pid identity reference
                (referenceSources reference) pollRefines before.1 allocatedAt.1 stoppedAt.1 observedAt.1 root allocated (same ▸ read)
            cases stopped with
            | error error =>
              exact retain_failure_prefix_preserves io memory partialIO prefixMemory native handle pid identity observed (.registrar error)
                observedAt after observedKnown sampled continued
            | ok ignored =>
              rcases prefixMemory.atomic.bind_inv continued with selecting | ⟨selectedAt, result, selected, continued⟩
              · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity observedAt after observedKnown selecting
              · have selectedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity observedAt selectedAt observedKnown
                  (prefixMemory.atomic.returned selected)
                obtain ⟨_, selected⟩ := memory.lift_inv selected
                cases result with
                | error error =>
                  rcases prefixMemory.atomic.bind_inv continued with marking | ⟨markedAt, ignored, marked, returned⟩
                  · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity selectedAt after selectedKnown marking
                  · have markedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity selectedAt markedAt selectedKnown
                      (prefixMemory.atomic.returned marked)
                    exact prefixMemory.atomic.pure_inv returned ▸ markedKnown
                | ok root =>
                  have known := select_root_refines io handle (Known pid identity) cacheRefines observed observedAt.1 selectedAt.1 root sampled selected
                  exact publish_finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root selectedAt after
                    selectedKnown known continued

inductive Writer : Type → Type where
  | await (root : RootEffects.Observation) : Writer (Except Error Completion)
  | poll : Writer (Except Error (Option Completion))
  | terminate : Writer (Except Error Completion)

def Writer.invoke (handle : Handle) : Writer α → Std.AtomicT OperationState IO α
  | .await root => handle.awaitBody root
  | .poll => handle.tryAwaitBody
  | .terminate => handle.terminateBody

theorem writer_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    {α : Type} (operation : Writer α)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (operation.invoke handle) before after) :
    StateKnown pid identity after.1 after.2 := by
  cases operation with
  | await root => exact await_prefix_preserves io memory partialIO prefixMemory native handle pid identity root cacheRefines before after initial execution
  | poll => exact try_await_prefix_preserves io memory partialIO prefixMemory native handle pid identity pollRefines before after initial execution
  | terminate =>
    exact terminate_prefix_preserves io memory partialIO prefixMemory native handle pid identity references referenceSources
      cacheRefines pollRefines before after initial execution

theorem source_execution_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (history : SourceHistory.SourceExecution memory.atomic exceptions prefixMemory.atomic (Writer.invoke handle)
      (ResourceAdvance []) before after) : StateKnown pid identity after.1 after.2 := by
  apply history.preserves memory.atomic exceptions prefixMemory.atomic (Writer.invoke handle) (ResourceAdvance [])
    (StateKnown pid identity)
    (fun operation first last result known ran => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources cacheRefines pollRefines operation first last known (prefixMemory.atomic.returned ran))
    (fun operation first last error known failed => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources cacheRefines pollRefines operation first last known (catching.failed failed))
    (fun operation first last known progressed => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources cacheRefines pollRefines operation first last known progressed)
    ?_ before after initial
  intro first last state known frame
  cases state with
  | live => trivial
  | terminal result => trivial
  | exited root retained => exact ⟨known.1, frame.kernel.reaped identity known.2⟩

def Initialized (io : MonadSemantics IO ResourceState) (handle : Handle) : Prop :=
  ∃ before after, io.execute (liftM (Std.Mutex.new OperationState.live)) before handle.operation after

theorem post_spawn_initializes_operation (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : ResourceState) (handle : Handle)
    (execution : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    Initialized io handle := by
  obtain ⟨spec, execution⟩ := execution
  obtain ⟨advancedAt, advanced, _, continued⟩ := io.bind_inv execution
  cases advanced with
  | error error =>
    obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
    cases (io.pure_inv impossible).1
  | ok advanced =>
    cases advanced
    obtain ⟨startupAt, startup, _, continued⟩ := io.bind_inv continued
    cases startup with
    | error error =>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
      cases (io.pure_inv impossible).1
    | ok ready =>
      obtain ⟨matchedAt, matched, _, continued⟩ := io.bind_inv continued
      cases matched with
      | error error =>
        obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
        cases (io.pure_inv impossible).1
      | ok matched =>
        cases matched
        dsimp only at continued
        split at continued
        · obtain ⟨gatedAt, gated, _, continued⟩ := io.bind_inv continued
          split at continued
          · cases (io.pure_inv continued).1
          · obtain ⟨allocatedAt, operation, allocated, returned⟩ := io.bind_inv continued
            obtain ⟨same, _⟩ := io.pure_inv returned
            cases same
            exact ⟨gatedAt, allocatedAt, allocated⟩
        · cases (io.pure_inv continued).1

theorem launch_source_initializes_operation
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (tasks : TaskEffects.Boundary base io)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (launcher : Launcher) (handle : Handle)
    (source : Process.CompletionSource.LaunchSource base io tasks memory references launcher handle) :
    Initialized io handle := by
  obtain ⟨child, name, owner, stdout, stderr, registration, coreBefore, spawnAfter,
    stdoutBefore, stderrBefore, completedBefore, _, _, _, _, _, _, _, completed, _⟩ := source
  obtain ⟨completedAfter, completed⟩ := completed
  exact post_spawn_initializes_operation io owner launcher child name stdout stderr completedBefore completedAfter handle completed

structure WriterSource (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic) (handle : Handle) where
  scope : SourceHistory.MutexSourceScope OperationState ResourceState Writer (Writer.invoke handle)
  native : SourceHistory.SourcePrefixBoundary OperationState ResourceState Writer io memory exceptions
    prefixMemory.atomic (Writer.invoke handle) (ResourceAdvance []) scope
  covered : handle.OperationCell (fun mutex => ∀ before initialized current state,
    io.execute (liftM (Std.Mutex.new OperationState.live)) before mutex initialized →
    memory.contents mutex current state → scope.covers mutex initialized current)

theorem initialized_contents_refine_reaping
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (source : WriterSource io memory partialIO prefixMemory exceptions handle)
    (initialized : Initialized io handle) :
    handle.OperationCell (fun mutex => ∀ current state, memory.contents mutex current state →
      StateKnown pid identity current state) := by
  obtain ⟨before, allocatedAt, allocated⟩ := initialized
  intro current state contents
  exact source_execution_preserves io memory partialIO prefixMemory exceptions catching native handle pid identity references
    referenceSources cacheRefines pollRefines (allocatedAt, .live) (current, state) trivial
    (source.native.observed allocated (source.covered before allocatedAt current state allocated contents) contents)

def FinishAction (handle : Handle) (root : RootEffects.Observation) (retained : Option Error) :
    Std.AtomicT OperationState IO (Except Error Completion) := handle.finishAndPublish root retained

/-- The control flow of a settlement writer. Keeping the call as syntax lets
us stop at the callee's entry even when its implementation is itself a bind. -/
inductive Body : Type → Type 1 where
  | done (value : α) : Body α
  | read (next : OperationState → Body α) : Body α
  | write (value : OperationState) (next : Body α) : Body α
  | lift (action : IO β) (next : β → Body α) : Body α
  | finish (root : RootEffects.Observation) (retained : Option Error) : Body (Except Error Completion)
  | map (action : Body α) (f : α → β) : Body β

def Body.run (handle : Handle) : Body α → Std.AtomicT OperationState IO α
  | .done result => pure result
  | .read next => do (next (← get)).run handle
  | .write value next => do set value; next.run handle
  | .lift action next => do (next (← action)).run handle
  | .finish root retained => FinishAction handle root retained
  | .map action f => do pure (f (← action.run handle))

private def marked (handle : Handle) (value : α) : Body α :=
  .lift (markUncertain handle.supervisor) fun _ => .done value

private def publish (root : RootEffects.Observation) (retained : Option Error := none) :
    Body (Except Error Completion) :=
  .write (.exited root retained) (.finish root retained)

private def failedTermination (handle : Handle)
    (observed : Option (Except IO.Error RootEffects.Observation)) (error : Error) : Body (Except Error Completion) :=
  match observed with
  | some (.ok root) =>
      if error.cleanupRetryable then .write (.exited root none) (.done (.error error))
      else publish root (some error)
  | some (.error _) => marked handle (.error error)
  | none => if error.cleanupRetryable then .done (.error error) else marked handle (.error error)

def Writer.body (handle : Handle) : Writer α → Body α
  | .await expected => .read fun state =>
    match state with
    | .terminal result => .done (Handle.replayTerminal "await" result)
    | .exited root retained =>
      if root = expected then .finish root retained else .done (.error (.process "await" "retained root exit changed"))
    | .live => .lift handle.cachedRoot fun result =>
      match result with
      | .error error => marked handle (.error error)
      | .ok root =>
        if root = expected then publish root else .done (.error (.process "await" "cached root exit changed"))
  | .poll => .read fun state =>
    match state with
    | .terminal result => .done ((Handle.replayTerminal "try await" result).map some)
    | .exited root retained => .map (.finish root retained) (·.map some)
    | .live => .lift handle.pollRoot fun result =>
      match result with
      | .error error => marked handle (.error (.process "poll child" (toString error)))
      | .ok none => .done (.ok none)
      | .ok (some root) => .write (.exited root none) (.map (.finish root none) (·.map some))
  | .terminate => .read fun state =>
    match state with
    | .terminal result => .done (Handle.replayTerminal "terminate" result)
    | .exited root retained => .finish root retained
    | .live =>
      .lift (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) fun reference =>
      .lift (handle.terminateIfLive reference) fun stopped =>
      .lift (reference.get : IO (Option (Except IO.Error RootEffects.Observation))) fun observed =>
        match fromRegistrar stopped with
        | .error error => failedTermination handle observed error
        | .ok () => .lift (handle.selectTerminationRoot observed) fun selected =>
          match selected with
          | .error error => marked handle (.error error)
          | .ok root => publish root

theorem Writer.run_body (handle : Handle) (writer : Writer α) :
    (writer.body handle).run handle = writer.invoke handle := by
  cases writer with
  | await expected =>
    unfold Writer.body Writer.invoke Handle.awaitBody
    rw [Body.run]
    congr 1
    funext state
    cases state with
    | terminal result => rfl
    | exited root retained => dsimp only; split <;> rfl
    | live =>
      dsimp only [Body.run]
      congr 1
      funext result
      cases result with
      | error error => rfl
      | ok root => dsimp only; split <;> rfl
  | poll =>
    unfold Writer.body Writer.invoke Handle.tryAwaitBody
    rw [Body.run]
    congr 1
    funext state
    cases state with
    | terminal result | exited => rfl
    | live =>
      dsimp only [Body.run]
      congr 1
      funext result
      cases result with
      | error error => rfl
      | ok result => cases result <;> rfl
  | terminate =>
    unfold Writer.body Writer.invoke Handle.terminateBody
    rw [Body.run]
    congr 1
    funext state
    cases state with
    | terminal result | exited => rfl
    | live =>
      dsimp only [Body.run]
      congr 1
      funext reference
      congr 1
      funext stopped
      congr 1
      funext observed
      cases stopped with
      | error error =>
        cases observed with
        | none =>
          dsimp only [fromRegistrar, Except.mapError, failedTermination, Handle.retainTerminationFailure]
          split <;> rfl
        | some observed =>
          cases observed with
          | error error => rfl
          | ok root =>
            dsimp only [fromRegistrar, Except.mapError, failedTermination, Handle.retainTerminationFailure]
            split <;> rfl
      | ok ignored =>
        cases ignored
        dsimp only [fromRegistrar, Except.mapError, Body.run]
        congr 1
        funext selected
        cases selected <;> rfl

/-- Exact finite execution up to the selected call. Reads and writes act
on the locked cell. Every lifted action preceding the call must have returned. -/
def Body.enters (io : MonadSemantics IO ResourceState) (root : RootEffects.Observation)
    (retained : Option Error) (atCall : ResourceState × OperationState) :
    Body α → ResourceState × OperationState → Prop
  | .done _, _ => False
  | .read next, before => (next before.2).enters io root retained atCall before
  | .write value next, before => next.enters io root retained atCall (before.1, value)
  | .lift action next, before => ∃ middle result, io.execute action before.1 result middle ∧
      (next result).enters io root retained atCall (middle, before.2)
  | .finish actual previous, before => actual = root ∧ previous = retained ∧ atCall = before
  | .map action _, before => action.enters io root retained atCall before

/-- Both the source and its interpretation are fixed by the selected writer. -/
structure Entry (io : MonadSemantics IO ResourceState) (handle : Handle) (writer : Writer α)
    (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState) : Prop where
  source : (writer.body handle).run handle = writer.invoke handle
  steps : (writer.body handle).enters io root retained atCall before

/-- Resuming a retained normal exit immediately enters the real finish action. -/
theorem normal_finish_entry (io : MonadSemantics IO ResourceState) (handle : Handle)
    (root : RootEffects.Observation) (world : ResourceState) :
    Entry io handle (.await root) root none (world, .exited root none) (world, .exited root none) := by
  refine ⟨Writer.run_body handle _, ?_⟩
  simp only [Writer.body, Body.enters, ↓reduceIte, and_self]

/-- A fresh, matching cache read publishes the observation before entering cleanup. -/
theorem live_finish_entry (io : MonadSemantics IO ResourceState) (handle : Handle)
    (root : RootEffects.Observation) (before entered : ResourceState)
    (read : handle.ReadsCachedRoot io before root entered) :
    Entry io handle (.await root) root none (before, .live) (entered, .exited root none) := by
  refine ⟨Writer.run_body handle _, entered, .ok root, read, ?_⟩
  simp only [publish, Body.enters, ↓reduceIte, and_self]

private theorem retained_entry {P : ResourceState → RootEffects.Observation → Prop}
    {actual root : RootEffects.Observation} {previous retained : Option Error}
    {world : ResourceState} {atCall : ResourceState × OperationState}
    (known : P world actual)
    (entered : actual = root ∧ previous = retained ∧ atCall = (world, .exited actual previous)) :
    atCall.2 = .exited root retained ∧ P atCall.1 root := by
  obtain ⟨rfl, rfl, rfl⟩ := entered
  exact ⟨rfl, known⟩

private theorem entry_projection
    (io : MonadSemantics IO ResourceState) (handle : Handle) (P : ResourceState → RootEffects.Observation → Prop)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → P after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → P after observation)
    (refRefines : ∀ reference before allocatedAt readAt after root,
      io.execute (IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))) before reference allocatedAt →
      io.execute reference.get readAt (some (.ok root)) after → P after root)
    {α : Type} (writer : Writer α) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (initial : ∀ actual previous, before.2 = .exited actual previous → P before.1 actual)
    (called : Entry io handle writer root retained before atCall) :
    atCall.2 = .exited root retained ∧ P atCall.1 root := by
  obtain ⟨world, state⟩ := before
  have steps := called.steps
  cases writer with
  | await expected =>
    cases state with
    | terminal => exact False.elim steps
    | exited actual previous =>
      dsimp only [Writer.body, Body.enters] at steps
      split at steps
      · exact retained_entry (actual := actual) (previous := previous) (world := world) (initial actual previous rfl) steps
      · exact False.elim steps
    | live =>
      obtain ⟨readAt, result, read, steps⟩ := steps
      cases result with
      | error error => obtain ⟨_, _, _, impossible⟩ := steps; exact False.elim impossible
      | ok observed =>
        dsimp only at steps
        split at steps
        · exact retained_entry (previous := none) (cacheRefines world readAt observed read) steps
        · exact False.elim steps
  | poll =>
    cases state with
    | terminal => exact False.elim steps
    | exited actual previous =>
      exact retained_entry (actual := actual) (previous := previous) (world := world) (initial actual previous rfl) steps
    | live =>
      obtain ⟨polledAt, result, polled, steps⟩ := steps
      cases result with
      | error error => obtain ⟨_, _, _, impossible⟩ := steps; exact False.elim impossible
      | ok result =>
        cases result with
        | none => exact False.elim steps
        | some observed =>
          exact retained_entry (previous := none) (pollRefines world polledAt observed polled) steps
  | terminate =>
    cases state with
    | terminal => exact False.elim steps
    | exited actual previous =>
      exact retained_entry (actual := actual) (previous := previous) (world := world) (initial actual previous rfl) steps
    | live =>
      obtain ⟨allocatedAt, reference, allocated, stoppedAt, stopped, _, observedAt, observed, read, steps⟩ := steps
      have sampled : ∀ observation, observed = some (.ok observation) → P observedAt observation := by
        intro observation same
        exact refRefines reference world allocatedAt stoppedAt observedAt observation allocated (same ▸ read)
      cases stopped with
      | error error =>
        cases observed with
        | none =>
          dsimp only [fromRegistrar, Except.mapError, failedTermination] at steps
          split at steps
          · exact False.elim steps
          · obtain ⟨_, _, _, impossible⟩ := steps; exact False.elim impossible
        | some observed =>
          cases observed with
          | error _ => obtain ⟨_, _, _, impossible⟩ := steps; exact False.elim impossible
          | ok actual =>
            dsimp only [fromRegistrar, Except.mapError, failedTermination] at steps
            split at steps
            · exact False.elim steps
            · exact retained_entry (previous := some (.registrar error)) (sampled actual rfl) steps
      | ok ignored =>
        cases ignored
        obtain ⟨selectedAt, result, selected, steps⟩ := steps
        cases result with
        | error error => obtain ⟨_, _, _, impossible⟩ := steps; exact False.elim impossible
        | ok actual =>
          have known := select_root_refines io handle P cacheRefines observed observedAt selectedAt actual sampled selected
          exact retained_entry (previous := none) known steps

/-- The writer's call always sees the exact exit and retained failure, independently of the reaping model. -/
theorem writer_entry_state
    (io : MonadSemantics IO ResourceState) (handle : Handle) (writer : Writer α)
    (root : RootEffects.Observation) (retained : Option Error) (before atCall : ResourceState × OperationState)
    (called : Entry io handle writer root retained before atCall) : atCall.2 = .exited root retained :=
  (entry_projection io handle (fun _ _ => True) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    writer root retained before atCall (by intros; trivial) called).1

theorem finish_entry_refines_reaping
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    {α : Type} (writer : Writer α) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (called : Entry io handle writer root retained before atCall) :
    atCall.2 = .exited root retained ∧ Known pid identity atCall.1 root := by
  apply entry_projection io handle (Known pid identity) cacheRefines pollRefines ?_
    writer root retained before atCall ?_ called
  · intro reference
    exact Observer.read_refines_reaping io partialIO references handle pid identity reference
      (referenceSources reference) pollRefines
  · intro actual previous same
    simpa only [same, StateKnown] using initial

def FinishDescendant (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (root : RootEffects.Observation) (retained : Option Error)
    (entered current : ResourceState) : Prop :=
  partialIO.progress (handle.finishAfterExit root retained) entered current

/-- The enclosing atomic activation and its actual callee prefix. -/
structure CleanupContext
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (handle : Handle) (current : ResourceState) where
  Result : Type
  writer : Writer Result
  root : RootEffects.Observation
  retained : Option Error
  acquired : ResourceState × OperationState
  atCall : ResourceState × OperationState
  contents : handle.OperationCell (fun mutex => memory.contents mutex acquired.1 acquired.2)
  called : Entry io handle writer root retained acquired atCall
  descendant : FinishDescendant io partialIO handle root retained atCall.1 current

theorem cleanup_context_refines_reaping
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (cacheRefines : ∀ before after observation, handle.ReadsCachedRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (source : WriterSource io memory partialIO prefixMemory exceptions handle)
    (initialized : Initialized io handle)
    (current : ResourceState) (context : CleanupContext io memory partialIO handle current) :
    current.kernel.rootReaped identity = true := by
  have knowledge := initialized_contents_refine_reaping io memory partialIO prefixMemory exceptions catching native handle pid identity
    references referenceSources cacheRefines pollRefines source initialized
  have initial := knowledge context.acquired.1 context.acquired.2 context.contents
  have entered := finish_entry_refines_reaping io partialIO handle pid identity
    references referenceSources cacheRefines pollRefines context.writer context.root context.retained
    context.acquired context.atCall initial context.called
  exact (entered.2.advance io partialIO native _ pid identity context.root context.atCall.1 current context.descendant).2

end Process.CompletionRootSource
