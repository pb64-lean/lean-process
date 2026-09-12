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
    (handle : Handle) (before after : ResourceState × OperationState) : Prop :=
  prefixMemory.atomic.progress handle.awaitBody before after

theorem await_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after →
      Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : AwaitProgress io memory partialIO prefixMemory handle before after) :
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
      rcases prefixMemory.atomic.bind_inv continued with reading | ⟨childAt, child, readChild, continued⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial reading
      · have childKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity before childAt initial
          (prefixMemory.atomic.returned readChild)
        cases child with
        | none => exact prefixMemory.atomic.pure_inv continued ▸ childKnown
        | some child =>
          rcases prefixMemory.atomic.bind_inv continued with waiting | ⟨waitedAt, result, waited, continued⟩
          · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity childAt after childKnown waiting
          · have waitedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity childAt waitedAt childKnown
              (prefixMemory.atomic.returned waited)
            obtain ⟨_, waited⟩ := memory.lift_inv waited
            cases result with
            | error error =>
              rcases prefixMemory.atomic.bind_inv continued with marking | ⟨markedAt, ignored, marked, returned⟩
              · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity waitedAt after waitedKnown marking
              · have markedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity waitedAt markedAt waitedKnown
                  (prefixMemory.atomic.returned marked)
                exact prefixMemory.atomic.pure_inv returned ▸ markedKnown
            | ok root =>
              exact publish_finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root waitedAt after
                waitedKnown (waitRefines childAt.1 waitedAt.1 root waited) continued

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
      rcases prefixMemory.atomic.bind_inv continued with reading | ⟨childAt, child, readChild, continued⟩
      · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial reading
      · have childKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity before childAt initial
          (prefixMemory.atomic.returned readChild)
        cases child with
        | none => exact prefixMemory.atomic.pure_inv continued ▸ childKnown
        | some child =>
          rcases prefixMemory.atomic.bind_inv continued with waiting | ⟨waitedAt, result, waited, continued⟩
          · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity childAt after childKnown waiting
          · have waitedKnown := lifted_preserves io memory partialIO prefixMemory native _ pid identity childAt waitedAt childKnown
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
                have known := pollRefines childAt.1 waitedAt.1 root waited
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

private theorem conditional_mark_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (condition : Bool) (before after : ResourceState × OperationState)
    (initial : StateKnown pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress
      (if condition then (markUncertain handle.supervisor : Std.AtomicT OperationState IO Unit) else pure ()) before after) :
    StateKnown pid identity after.1 after.2 := by
  split at execution
  · exact lifted_preserves io memory partialIO prefixMemory native _ pid identity before after initial execution
  · exact prefixMemory.atomic.pure_inv execution ▸ initial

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
    rcases prefixMemory.atomic.bind_inv execution with idle | ⟨idleAt, ignored, idle, marked⟩
    · exact prefixMemory.atomic.pure_inv idle ▸ initial
    · have same := (memory.atomic.pure_inv idle).2
      exact conditional_mark_preserves io memory partialIO prefixMemory native handle pid identity _ idleAt after
        (same ▸ initial) marked
  | some observed =>
    cases observed with
    | error error =>
      rcases prefixMemory.atomic.bind_inv execution with idle | ⟨idleAt, ignored, idle, marked⟩
      · exact prefixMemory.atomic.pure_inv idle ▸ initial
      · have same := (memory.atomic.pure_inv idle).2
        exact conditional_mark_preserves io memory partialIO prefixMemory native handle pid identity _ idleAt after
          (same ▸ initial) marked
    | ok root =>
      have known := known root rfl
      rcases prefixMemory.atomic.bind_inv execution with publishing | ⟨storedAt, ignored, stored, marked⟩
      · exact set_preserves io memory partialIO prefixMemory pid identity before after (.exited root none) initial known publishing
      · have same := memory.set_inv stored
        exact conditional_mark_preserves io memory partialIO prefixMemory native handle pid identity _ storedAt after
          (by simpa only [same, StateKnown] using known) marked

private theorem select_root_refines
    (io : MonadSemantics IO ResourceState) (handle : Handle) (pid : UInt32) (identity : Nat)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (observed : Option (Except IO.Error RootEffects.Observation)) (before after : ResourceState)
    (root : RootEffects.Observation)
    (known : ∀ root, observed = some (.ok root) → Known pid identity before root)
    (execution : io.execute (handle.selectTerminationRoot observed) before (.ok root) after) :
    Known pid identity after root := by
  cases observed with
  | none =>
    obtain ⟨childAt, child, _, continued⟩ := io.bind_inv execution
    cases child with
    | none => cases (io.pure_inv continued).1
    | some child => exact waitRefines childAt after root continued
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
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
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
              rcases prefixMemory.atomic.bind_inv continued with retaining | ⟨retainedAt, ignored, retained, returned⟩
              · exact retain_failure_prefix_preserves io memory partialIO prefixMemory native handle pid identity observed _
                  observedAt after observedKnown sampled retaining
              · have retainedKnown := retain_failure_prefix_preserves io memory partialIO prefixMemory native handle pid identity observed _
                  observedAt retainedAt observedKnown sampled (prefixMemory.atomic.returned retained)
                exact prefixMemory.atomic.pure_inv returned ▸ retainedKnown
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
                  have known := select_root_refines io handle pid identity waitRefines observed observedAt.1 selectedAt.1 root sampled selected
                  exact publish_finish_prefix_preserves io memory partialIO prefixMemory native handle pid identity root selectedAt after
                    selectedKnown known continued

inductive Writer : Type → Type where
  | await : Writer (Except Error Completion)
  | poll : Writer (Except Error (Option Completion))
  | terminate : Writer (Except Error Completion)

def Writer.invoke (handle : Handle) : Writer α → Std.AtomicT OperationState IO α
  | .await => handle.awaitBody
  | .poll => handle.tryAwaitBody
  | .terminate => handle.terminateBody

theorem writer_prefix_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    {α : Type} (operation : Writer α)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (execution : prefixMemory.atomic.progress (operation.invoke handle) before after) :
    StateKnown pid identity after.1 after.2 := by
  cases operation with
  | await => exact await_prefix_preserves io memory partialIO prefixMemory native handle pid identity waitRefines before after initial execution
  | poll => exact try_await_prefix_preserves io memory partialIO prefixMemory native handle pid identity pollRefines before after initial execution
  | terminate =>
    exact terminate_prefix_preserves io memory partialIO prefixMemory native handle pid identity references referenceSources
      waitRefines pollRefines before after initial execution

theorem source_execution_preserves
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (before after : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (history : SourceHistory.SourceExecution memory.atomic exceptions prefixMemory.atomic (Writer.invoke handle)
      (ResourceAdvance []) before after) : StateKnown pid identity after.1 after.2 := by
  apply history.preserves memory.atomic exceptions prefixMemory.atomic (Writer.invoke handle) (ResourceAdvance [])
    (StateKnown pid identity)
    (fun operation first last result known ran => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources waitRefines pollRefines operation first last known (prefixMemory.atomic.returned ran))
    (fun operation first last error known failed => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources waitRefines pollRefines operation first last known (catching.failed failed))
    (fun operation first last known progressed => writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity
      references referenceSources waitRefines pollRefines operation first last known progressed)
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
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (source : WriterSource io memory partialIO prefixMemory exceptions handle)
    (initialized : Initialized io handle) :
    handle.OperationCell (fun mutex => ∀ current state, memory.contents mutex current state →
      StateKnown pid identity current state) := by
  obtain ⟨before, allocatedAt, allocated⟩ := initialized
  intro current state contents
  exact source_execution_preserves io memory partialIO prefixMemory exceptions catching native handle pid identity references
    referenceSources waitRefines pollRefines (allocatedAt, .live) (current, state) trivial
    (source.native.observed allocated (source.covered before allocatedAt current state allocated contents) contents)

def FinishAction (handle : Handle) (root : RootEffects.Observation) (retained : Option Error) :
    Std.AtomicT OperationState IO (Except Error Completion) := handle.finishAndPublish root retained

/-- Direct calls within one atomic activation, stopping at the selected callee's entry. -/
structure EntryBoundary (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) where
  calls : {α : Type} → Std.AtomicT OperationState IO α → RootEffects.Observation → Option Error →
    (ResourceState × OperationState) → (ResourceState × OperationState) → Prop
  progress : ∀ {α} {action : Std.AtomicT OperationState IO α} {root retained before atCall},
    calls action root retained before atCall → prefixMemory.atomic.progress action before atCall
  bind_inv : ∀ {α β} {action : Std.AtomicT OperationState IO α} {next : α → Std.AtomicT OperationState IO β}
    {root retained before atCall}, calls (action >>= next) root retained before atCall →
      calls action root retained before atCall ∨
        ∃ middle result, memory.atomic.execute action before result middle ∧ calls (next result) root retained middle atCall
  pure_inv : ∀ {α} {value : α} {root retained before atCall}, ¬ calls (pure value) root retained before atCall
  get_inv : ∀ {root retained before atCall}, ¬ calls get root retained before atCall
  set_inv : ∀ {value : OperationState} {root retained before atCall}, ¬ calls (set value) root retained before atCall
  lift_inv : ∀ {α} {action : IO α} {root retained before atCall}, ¬ calls (liftM action) root retained before atCall
  finish_inv : ∀ {actualRoot actualRetained root retained before atCall},
    calls (FinishAction handle actualRoot actualRetained) root retained before atCall →
      actualRoot = root ∧ actualRetained = retained ∧ atCall = before

private theorem finish_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (actualRoot root : RootEffects.Observation) (actualRetained retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (initial : before.2 = .exited actualRoot actualRetained)
    (called : entry.calls (FinishAction handle actualRoot actualRetained) root retained before atCall) :
    atCall.2 = .exited root retained := by
  obtain ⟨sameRoot, sameRetained, sameWorld⟩ := entry.finish_inv called
  simpa only [sameWorld, sameRoot, sameRetained] using initial

private theorem publish_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (actualRoot root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (called : entry.calls (do set (OperationState.exited actualRoot none); FinishAction handle actualRoot none)
      root retained before atCall) : atCall.2 = .exited root retained := by
  rcases entry.bind_inv called with writing | ⟨storedAt, ignored, stored, continued⟩
  · exact False.elim (entry.set_inv writing)
  · exact finish_entry_state io memory partialIO prefixMemory handle entry actualRoot root none retained storedAt atCall
      (congrArg Prod.snd (memory.set_inv stored)) continued

private theorem marking_no_entry
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    {α : Type} (value : α) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (called : entry.calls (do markUncertain handle.supervisor; pure value) root retained before atCall) : False := by
  rcases entry.bind_inv called with marking | ⟨_, _, _, returned⟩
  · exact entry.lift_inv marking
  · exact entry.pure_inv returned

theorem await_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (root : RootEffects.Observation) (retained : Option Error) (before atCall : ResourceState × OperationState)
    (called : entry.calls (Writer.invoke handle .await) root retained before atCall) :
    atCall.2 = .exited root retained := by
  rcases entry.bind_inv called with reading | ⟨readAt, state, read, continued⟩
  · exact False.elim (entry.get_inv reading)
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact False.elim (entry.pure_inv continued)
    | exited observed retainedError =>
      exact finish_entry_state io memory partialIO prefixMemory handle entry observed root retainedError retained before atCall same.symm continued
    | live =>
      rcases entry.bind_inv continued with reading | ⟨childAt, child, _, continued⟩
      · exact False.elim (entry.lift_inv reading)
      · cases child with
        | none => exact False.elim (entry.pure_inv continued)
        | some child =>
          rcases entry.bind_inv continued with waiting | ⟨waitedAt, result, _, continued⟩
          · exact False.elim (entry.lift_inv waiting)
          · cases result with
            | error error => exact False.elim (marking_no_entry io memory partialIO prefixMemory handle entry _ root retained waitedAt atCall continued)
            | ok observed => exact publish_entry_state io memory partialIO prefixMemory handle entry observed root retained waitedAt atCall continued

private theorem mapped_entry_state {α β : Type}
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (action : Std.AtomicT OperationState IO α) (f : α → β) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (source : entry.calls action root retained before atCall → atCall.2 = .exited root retained)
    (called : entry.calls (do pure (f (← action))) root retained before atCall) :
    atCall.2 = .exited root retained := by
  rcases entry.bind_inv called with running | ⟨_, _, _, returned⟩
  · exact source running
  · exact False.elim (entry.pure_inv returned)

theorem try_await_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (root : RootEffects.Observation) (retained : Option Error) (before atCall : ResourceState × OperationState)
    (called : entry.calls (Writer.invoke handle .poll) root retained before atCall) :
    atCall.2 = .exited root retained := by
  rcases entry.bind_inv called with reading | ⟨readAt, state, read, continued⟩
  · exact False.elim (entry.get_inv reading)
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact False.elim (entry.pure_inv continued)
    | exited observed retainedError =>
      exact mapped_entry_state io memory partialIO prefixMemory handle entry _ _ root retained before atCall
        (finish_entry_state io memory partialIO prefixMemory handle entry observed root retainedError retained before atCall same.symm) continued
    | live =>
      rcases entry.bind_inv continued with reading | ⟨childAt, child, _, continued⟩
      · exact False.elim (entry.lift_inv reading)
      · cases child with
        | none => exact False.elim (entry.pure_inv continued)
        | some child =>
          rcases entry.bind_inv continued with polling | ⟨polledAt, result, _, continued⟩
          · exact False.elim (entry.lift_inv polling)
          · cases result with
            | error error => exact False.elim (marking_no_entry io memory partialIO prefixMemory handle entry _ root retained polledAt atCall continued)
            | ok result =>
              cases result with
              | none => exact False.elim (entry.pure_inv continued)
              | some observed =>
                rcases entry.bind_inv continued with publishing | ⟨storedAt, ignored, stored, continued⟩
                · exact False.elim (entry.set_inv publishing)
                · exact mapped_entry_state io memory partialIO prefixMemory handle entry _ _ root retained storedAt atCall
                    (finish_entry_state io memory partialIO prefixMemory handle entry observed root none retained storedAt atCall
                      (congrArg Prod.snd (memory.set_inv stored))) continued

private theorem conditional_mark_no_entry
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (condition : Bool) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (called : entry.calls
      (if condition then (markUncertain handle.supervisor : Std.AtomicT OperationState IO Unit) else pure ())
      root retained before atCall) : False := by
  split at called
  · exact entry.lift_inv called
  · exact entry.pure_inv called

private theorem retain_failure_no_entry
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (observed : Option (Except IO.Error RootEffects.Observation)) (error : Error)
    (root : RootEffects.Observation) (retained : Option Error) (before atCall : ResourceState × OperationState)
    (called : entry.calls (handle.retainTerminationFailure observed error) root retained before atCall) : False := by
  cases observed with
  | none =>
    rcases entry.bind_inv called with idle | ⟨markedAt, ignored, _, marked⟩
    · exact entry.pure_inv idle
    · exact conditional_mark_no_entry io memory partialIO prefixMemory handle entry _ root retained markedAt atCall marked
  | some observed =>
    cases observed with
    | error error =>
      rcases entry.bind_inv called with idle | ⟨markedAt, ignored, _, marked⟩
      · exact entry.pure_inv idle
      · exact conditional_mark_no_entry io memory partialIO prefixMemory handle entry _ root retained markedAt atCall marked
    | ok observed =>
      rcases entry.bind_inv called with publishing | ⟨markedAt, ignored, _, marked⟩
      · exact entry.set_inv publishing
      · exact conditional_mark_no_entry io memory partialIO prefixMemory handle entry _ root retained markedAt atCall marked

theorem terminate_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (root : RootEffects.Observation) (retained : Option Error) (before atCall : ResourceState × OperationState)
    (called : entry.calls (Writer.invoke handle .terminate) root retained before atCall) :
    atCall.2 = .exited root retained := by
  rcases entry.bind_inv called with reading | ⟨readAt, state, read, continued⟩
  · exact False.elim (entry.get_inv reading)
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    cases state with
    | terminal result => exact False.elim (entry.pure_inv continued)
    | exited observed retainedError =>
      exact finish_entry_state io memory partialIO prefixMemory handle entry observed root retainedError retained before atCall same.symm continued
    | live =>
      rcases entry.bind_inv continued with allocating | ⟨allocatedAt, reference, _, continued⟩
      · exact False.elim (entry.lift_inv allocating)
      · rcases entry.bind_inv continued with stopping | ⟨stoppedAt, stopped, _, continued⟩
        · exact False.elim (entry.lift_inv stopping)
        · rcases entry.bind_inv continued with reading | ⟨observedAt, observed, _, continued⟩
          · exact False.elim (entry.lift_inv reading)
          · cases stopped with
            | error error =>
              rcases entry.bind_inv continued with retaining | ⟨_, _, _, returned⟩
              · exact False.elim (retain_failure_no_entry io memory partialIO prefixMemory handle entry observed _ root retained observedAt atCall retaining)
              · exact False.elim (entry.pure_inv returned)
            | ok ignored =>
              rcases entry.bind_inv continued with selecting | ⟨selectedAt, selected, _, continued⟩
              · exact False.elim (entry.lift_inv selecting)
              · cases selected with
                | error error => exact False.elim (marking_no_entry io memory partialIO prefixMemory handle entry _ root retained selectedAt atCall continued)
                | ok observed => exact publish_entry_state io memory partialIO prefixMemory handle entry observed root retained selectedAt atCall continued

theorem writer_entry_state
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle)
    {α : Type} (writer : Writer α) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState)
    (called : entry.calls (writer.invoke handle) root retained before atCall) :
    atCall.2 = .exited root retained := by
  cases writer with
  | await => exact await_entry_state io memory partialIO prefixMemory handle entry root retained before atCall called
  | poll => exact try_await_entry_state io memory partialIO prefixMemory handle entry root retained before atCall called
  | terminate => exact terminate_entry_state io memory partialIO prefixMemory handle entry root retained before atCall called

theorem finish_entry_refines_reaping
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (entry : EntryBoundary io memory partialIO prefixMemory handle)
    {α : Type} (writer : Writer α) (root : RootEffects.Observation) (retained : Option Error)
    (before atCall : ResourceState × OperationState) (initial : StateKnown pid identity before.1 before.2)
    (called : entry.calls (writer.invoke handle) root retained before atCall) : Known pid identity atCall.1 root := by
  have state := writer_entry_state io memory partialIO prefixMemory handle entry writer root retained before atCall called
  have known := writer_prefix_preserves io memory partialIO prefixMemory native handle pid identity references referenceSources
    waitRefines pollRefines writer before atCall initial (entry.progress called)
  simpa only [state, StateKnown] using known

def FinishDescendant (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (handle : Handle) (root : RootEffects.Observation) (retained : Option Error)
    (entered current : ResourceState) : Prop :=
  partialIO.progress (handle.finishAfterExit root retained) entered current

/-- The enclosing atomic activation and its actual callee prefix. -/
structure CleanupContext
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (handle : Handle) (entry : EntryBoundary io memory partialIO prefixMemory handle) (current : ResourceState) where
  Result : Type
  writer : Writer Result
  root : RootEffects.Observation
  retained : Option Error
  acquired : ResourceState × OperationState
  atCall : ResourceState × OperationState
  contents : handle.OperationCell (fun mutex => memory.contents mutex acquired.1 acquired.2)
  called : entry.calls (writer.invoke handle) root retained acquired atCall
  descendant : FinishDescendant io partialIO handle root retained atCall.1 current

theorem cleanup_context_refines_reaping
    (io : MonadSemantics IO ResourceState) (memory : Memory.Boundary OperationState ResourceState io)
    (partialIO : PrefixSemantics IO io) (prefixMemory : Memory.PrefixBoundary OperationState ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT OperationState IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT OperationState IO) memory.atomic prefixMemory.atomic exceptions)
    (native : ReapingBoundary io partialIO) (handle : Handle) (pid : UInt32) (identity : Nat)
    (references : Memory.RefBoundary (Option (Except IO.Error RootEffects.Observation)) ResourceState io)
    (referenceSources : ∀ reference, Observer.Control io partialIO references handle reference)
    (waitRefines : ∀ before after observation, handle.WaitsRoot io before observation after → Known pid identity after observation)
    (pollRefines : ∀ before after observation, handle.PollsRoot io before observation after → Known pid identity after observation)
    (source : WriterSource io memory partialIO prefixMemory exceptions handle)
    (initialized : Initialized io handle)
    (entry : EntryBoundary io memory partialIO prefixMemory handle)
    (current : ResourceState) (context : CleanupContext io memory partialIO prefixMemory handle entry current) :
    current.kernel.rootReaped identity = true := by
  have knowledge := initialized_contents_refine_reaping io memory partialIO prefixMemory exceptions catching native handle pid identity
    references referenceSources waitRefines pollRefines source initialized
  have initial := knowledge context.acquired.1 context.acquired.2 context.contents
  have entered := finish_entry_refines_reaping io memory partialIO prefixMemory native handle pid identity
    references referenceSources waitRefines pollRefines entry context.writer context.root context.retained
    context.acquired context.atCall initial context.called
  exact (entered.advance io partialIO native _ pid identity context.root context.atCall.1 current context.descendant).2

end Process.CompletionRootSource
