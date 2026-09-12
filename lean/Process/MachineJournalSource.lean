module

public import Process.SessionDuplex
public import Process.InvocationTreeSource

public section

namespace Process.MachineJournalSource

open Process.Effect Process.SessionDuplex

variable {Target : Type → Type}

structure Entry (state world : Type) where
  state : state
  before : world

structure Returned (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (first last : Entry state world) where
  result : {value // ∃ trace, Executes (machine.step first.state) trace value}
  executed : io.execute ((machine.step first.state).interpret invoke) first.before result last.before
  continued : result.val = .inr last.state

/-- One actual activation of a generic loop. Completed iterations retain their
returned values and native execution observations. The final activation has no
required result, so an invoked continuation may fail or remain suspended. -/
structure Journal (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world) where
  count : Nat
  entry : Nat → Entry state world
  initialState : (entry 0).state = initial
  initialWorld : (entry 0).before = started
  returned : ∀ index, index < count → Returned io machine invoke (entry index) (entry (index + 1))

inductive Iterations (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) : Entry state world → Entry state world → Prop where
  | initial : Iterations io machine invoke first first
  | next : Iterations io machine invoke first middle → Returned io machine invoke middle last →
      Iterations io machine invoke first last

theorem Journal.segment (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started) (first last : Nat)
    (ordered : first ≤ last) (bounded : last ≤ journal.count) :
    Iterations io machine invoke (journal.entry first) (journal.entry last) := by
  induction last with
  | zero =>
    have same : first = 0 := by omega
    subst first
    exact .initial
  | succ last ih =>
    by_cases same : first = last + 1
    · subst first; exact .initial
    · exact .next (ih (by omega) (by omega)) (journal.returned last (by omega))

private theorem reaches_append {Op : Type → Type} (machine : Machine Op state value)
    (first middle last : state) (earlier later : List (Event Op))
    (previous : MachineReaches machine first earlier middle)
    (suffix : MachineReaches machine middle later last) :
    MachineReaches machine first (earlier ++ later) last := by
  induction previous with
  | here => exact suffix
  | step ran rest ih => simpa only [List.append_assoc] using MachineReaches.step ran (ih suffix)

theorem Iterations.source_prefix (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (first last : Entry state world)
    (iterations : Iterations io machine invoke first last) :
    ∃ trace, MachineReaches machine first.state trace last.state ∧
      Observes (fun before operation result after => io.execute (invoke operation) before result after)
        first.before trace last.before := by
  induction iterations with
  | initial => exact ⟨[], .here, .nil⟩
  | @next middle last previous returned ih =>
    obtain ⟨earlierTrace, reached, observed⟩ := ih
    obtain ⟨trace, executed, current⟩ := Program.interpret_refines io
      (fun before operation result after => io.execute (invoke operation) before result after)
      invoke (fun ran => ran) _ _ _ returned.result returned.executed
    rw [returned.continued] at executed
    have next : MachineReaches machine middle.state trace last.state := by
      simpa only [List.append_nil] using MachineReaches.step executed (.here : MachineReaches machine last.state [] last.state)
    exact ⟨earlierTrace ++ trace, reaches_append machine _ _ _ earlierTrace trace reached next,
      observed.append current⟩

theorem Journal.prefix (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started) (index : Nat) (bounded : index ≤ journal.count) :
    ∃ trace, MachineReaches machine initial trace (journal.entry index).state ∧
      Observes (fun before operation result after => io.execute (invoke operation) before result after)
        started trace (journal.entry index).before := by
  obtain ⟨trace, reached, observed⟩ := Iterations.source_prefix io machine invoke _ _
    (journal.segment io machine invoke initial started 0 index (Nat.zero_le _) bounded)
  rw [journal.initialState] at reached
  rw [journal.initialWorld] at observed
  exact ⟨trace, reached, observed⟩

/-- Native call-stack positions in one shared loop activation. The index is
attached to the native invocation token; it contains no application state or
protocol alignment assertion. -/
structure CallPositions (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started)
    (calls : {α β : Type} → IO α → Target β → Nat → world → world → Prop)
    (position : world → Nat) where
  index : Nat → Nat
  entered : ∀ {α} {target : Target α} {token calledAt},
    calls (machine.interpret invoke initial) target token started calledAt →
      index token ≤ journal.count ∧
      calls ((machine.step (journal.entry (index token)).state).interpret invoke)
        target token (journal.entry (index token)).before calledAt
  ordered : ∀ {α β} {first : Target α} {last : Target β} {firstToken lastToken firstAt lastAt},
    calls (machine.interpret invoke initial) first firstToken started firstAt →
    calls (machine.interpret invoke initial) last lastToken started lastAt →
    position firstAt ≤ position lastAt → index firstToken ≤ index lastToken

theorem CallPositions.between (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started)
    (calls : {α β : Type} → IO α → Target β → Nat → world → world → Prop)
    (position : world → Nat) (native : CallPositions (Target := Target) io machine invoke initial started journal (@calls) position)
    (first : Target α) (last : Target β) (firstToken lastToken : Nat) (firstAt lastAt : world)
    (firstCall : calls (machine.interpret invoke initial) first firstToken started firstAt)
    (lastCall : calls (machine.interpret invoke initial) last lastToken started lastAt)
    (ordered : position firstAt ≤ position lastAt) :
    Iterations io machine invoke (journal.entry (native.index firstToken)) (journal.entry (native.index lastToken)) :=
  journal.segment io machine invoke initial started _ _ (native.ordered firstCall lastCall ordered) (native.entered lastCall).1

/-- Each recorded iteration and each nested native call refer to the same
invocation tree. In particular, a completed iteration cannot be reconstructed
with a different returned child value when another call selects it. -/
structure Activations (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started)
    (calls : {α β : Type} → IO α → Target β → Nat → world → world → Prop)
    (position : world → Nat)
    (positions : CallPositions io machine invoke initial started journal (@calls) position)
    (tree : InvocationTreeSource.Boundary io Target) where
  invocation : Nat → Nat
  returned : ∀ index (bounded : index < journal.count),
    tree.returned (invocation index) ((machine.step (journal.entry index).state).interpret invoke)
      (journal.entry index).before (journal.returned index bounded).result (journal.entry (index + 1)).before
  entered : ∀ {α} {target : Target α} {token calledAt},
    calls (machine.interpret invoke initial) target token started calledAt →
      tree.entered (invocation (positions.index token))
        ((machine.step (journal.entry (positions.index token)).state).interpret invoke)
        target token (journal.entry (positions.index token)).before calledAt

theorem Activations.completed_call (io : MonadSemantics IO world) (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (started : world)
    (journal : Journal io machine invoke initial started)
    (calls : {α β : Type} → IO α → Target β → Nat → world → world → Prop)
    (position : world → Nat)
    (positions : CallPositions io machine invoke initial started journal (@calls) position)
    (tree : InvocationTreeSource.Boundary io Target)
    (activations : Activations io machine invoke initial started journal (@calls) position positions tree)
    (target : Target α) (token : Nat) (calledAt : world)
    (called : calls (machine.interpret invoke initial) target token started calledAt)
    (completed : positions.index token < journal.count) :
    ∃ trace,
      InvocationTreeSource.Run io tree invoke (machine.step (journal.entry (positions.index token)).state)
        (activations.invocation (positions.index token)) (journal.entry (positions.index token)).before trace
        (.inr (journal.entry (positions.index token + 1)).state) (journal.entry (positions.index token + 1)).before ∧
      InvocationTreeSource.Located io tree invoke (machine.step (journal.entry (positions.index token)).state)
        trace target token (journal.entry (positions.index token)).before calledAt (journal.entry (positions.index token + 1)).before := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke
    (machine.step (journal.entry (positions.index token)).state) _ _ _ _ (activations.returned _ completed)
  have located := run.locate_checked io tree invoke _ _ _ _ _ _ _ target token (activations.entered called)
  rw [(journal.returned _ completed).continued] at run
  exact ⟨trace, run, located⟩

end Process.MachineJournalSource
