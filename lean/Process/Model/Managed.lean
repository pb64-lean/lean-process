module

public section

/-!
# Managed-child supervisor state

The runtime may advance only through the custody order represented here.  In
particular, the child gate cannot be released before secure logs, an exact
ready PID, and guard registration all exist; and completion cannot become
visible before the process group is proved absent, external guard custody is
released, the local registration handle is closed, and both pumps are drained.
Uncertainty is monotone and freezes ordinary advancement so a caller cannot
accidentally turn an ambiguous resource state into successful completion.
-/

namespace Process.Model.Managed

inductive Phase where
  | prepared
  | spawned
  | ready
  | registered
  | released
  | rootExited
  | groupAbsent
  | registrationClosed
  | closed
deriving BEq, DecidableEq, Repr

/-- Explicit supervisor facts, constructible only by this reducer. -/
structure State where
  private mk ::
  phase : Phase
  logsSecured : Bool
  logsOpen : Bool
  childSpawned : Bool
  readyPidMatches : Bool
  guardRegistered : Bool
  gateReleased : Bool
  rootExitObserved : Bool
  groupAbsenceProved : Bool
  pumpsAreDrained : Bool
  guardCustodyReleased : Bool
  registrationHandleClosed : Bool
  uncertain : Bool
  private consistent :
    match phase with
    | .prepared =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = false ∧ readyPidMatches = false ∧
          guardRegistered = false ∧ gateReleased = false ∧
          rootExitObserved = false ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .spawned =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = false ∧
          guardRegistered = false ∧ gateReleased = false ∧
          rootExitObserved = false ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .ready =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = false ∧ gateReleased = false ∧
          rootExitObserved = false ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .registered =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = true ∧ gateReleased = false ∧
          rootExitObserved = false ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .released =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = true ∧ gateReleased = true ∧
          rootExitObserved = false ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .rootExited =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = true ∧ gateReleased = true ∧
          rootExitObserved = true ∧ groupAbsenceProved = false ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = false ∧
          registrationHandleClosed = false
    | .groupAbsent =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = false ∧ gateReleased = true ∧
          rootExitObserved = true ∧ groupAbsenceProved = true ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = true ∧
          registrationHandleClosed = false
    | .registrationClosed =>
        logsSecured = true ∧ logsOpen = true ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = false ∧ gateReleased = true ∧
          rootExitObserved = true ∧ groupAbsenceProved = true ∧
          pumpsAreDrained = false ∧ guardCustodyReleased = true ∧
          registrationHandleClosed = true
    | .closed =>
        logsSecured = true ∧ logsOpen = false ∧ childSpawned = true ∧ readyPidMatches = true ∧
          guardRegistered = false ∧ gateReleased = true ∧
          rootExitObserved = true ∧ groupAbsenceProved = true ∧
          pumpsAreDrained = true ∧ guardCustodyReleased = true ∧
          registrationHandleClosed = true

namespace State

def prepared : State :=
  .mk .prepared true true false false false false false false false false false false
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Gate release always retains every prerequisite custody fact. -/
def GateReleaseInvariant (state : State) : Prop :=
  state.gateReleased = true →
      state.logsSecured = true ∧ state.childSpawned = true ∧
      state.readyPidMatches = true ∧
      (state.guardRegistered = true ∨ state.guardCustodyReleased = true)

/-- Visible completion implies every externally owned resource was discharged. -/
def CompletionInvariant (state : State) : Prop :=
    state.phase = .closed →
    state.groupAbsenceProved = true ∧ state.pumpsAreDrained = true ∧
      state.guardCustodyReleased = true ∧
      state.registrationHandleClosed = true ∧ state.logsOpen = false

theorem gate_release_invariant (state : State) : state.GateReleaseInvariant := by
  rcases state with ⟨phase, logsSecured, logsOpen, childSpawned, readyPidMatches,
    guardRegistered, gateReleased, rootExitObserved, groupAbsenceProved,
    pumpsAreDrained, guardCustodyReleased, registrationHandleClosed,
    uncertain, consistent⟩
  cases phase <;> simp_all [GateReleaseInvariant]

theorem completion_invariant (state : State) : state.CompletionInvariant := by
  rcases state with ⟨phase, logsSecured, logsOpen, childSpawned, readyPidMatches,
    guardRegistered, gateReleased, rootExitObserved, groupAbsenceProved,
    pumpsAreDrained, guardCustodyReleased, registrationHandleClosed,
    uncertain, consistent⟩
  cases phase <;> simp_all [CompletionInvariant]

end State

inductive Command where
  | childSpawned
  | readyPidMatched
  | registerAcknowledged
  | gateWriteAcknowledged
  | rootExitObserved
  | groupAbsenceAndCustodyReleaseAcknowledged
  | pumpsDrained
  | registrationCloseAcknowledged
  | waitInterrupted
  | uncertainty
deriving BEq, DecidableEq, Repr

inductive Decision where
  | advanced
  | forbidden
  | retryWait
  | uncertaintyRetained
deriving BEq, DecidableEq, Repr

structure Transition where
  state : State
  decision : Decision

private def advance (state : State) (command : Command) : Option State :=
  match state.phase, command with
  | .prepared, .childSpawned =>
      some (.mk .spawned true true true false false false false false false false false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .spawned, .readyPidMatched =>
      some (.mk .ready true true true true false false false false false false false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .ready, .registerAcknowledged =>
      some (.mk .registered true true true true true false false false false false false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .registered, .gateWriteAcknowledged =>
      some (.mk .released true true true true true true false false false false false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .released, .rootExitObserved =>
      some (.mk .rootExited true true true true true true true false false false false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .rootExited, .groupAbsenceAndCustodyReleaseAcknowledged =>
      some (.mk .groupAbsent true true true true false true true true false true false false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .groupAbsent, .registrationCloseAcknowledged =>
      some (.mk .registrationClosed true true true true false true true true false true true false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | .registrationClosed, .pumpsDrained =>
      some (.mk .closed true false true true false true true true true true true false
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | _, _ => none

/-- A wait interrupted before returning a status leaves the wait right intact. -/
def waitFailure (interrupted : Bool) : Command :=
  if interrupted then .waitInterrupted else .uncertainty

/-- Apply one supervisor observation. Uncertainty freezes normal advancement. -/
def step (state : State) (command : Command) : Transition :=
  if command == .waitInterrupted then
    ⟨state, .retryWait⟩
  else if command == .uncertainty then
    ⟨{ state with uncertain := true }, .uncertaintyRetained⟩
  else if state.uncertain then
    ⟨state, .forbidden⟩
  else
    match advance state command with
    | some next => ⟨next, .advanced⟩
    | none => ⟨state, .forbidden⟩

theorem interrupted_wait_preserves_custody (state : State) :
    (step state (waitFailure true)).decision = .retryWait ∧
    (step state (waitFailure true)).state = state ∧
    step (step state (waitFailure true)).state .rootExitObserved = step state .rootExitObserved :=
  ⟨rfl, rfl, rfl⟩

theorem uncertainty_is_monotone (state : State) (command : Command) :
    state.uncertain = true → (step state command).state.uncertain = true := by
  intro uncertain
  simp only [step]
  split <;> simp_all <;> split <;> simp_all

theorem step_preserves_gate_release_invariant
    (state : State) (command : Command) :
    (step state command).state.GateReleaseInvariant :=
  (step state command).state.gate_release_invariant

theorem step_preserves_completion_invariant
    (state : State) (command : Command) :
    (step state command).state.CompletionInvariant :=
  (step state command).state.completion_invariant

end Process.Model.Managed
