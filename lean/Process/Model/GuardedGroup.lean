module

public section

/-!
# Staged guard-owned process-group custody

`REGISTER` creates only tentative, non-signaling custody.  An external owner
must revalidate the process identity before `CONFIRM` enables signaling.
`ABORT` consumes tentative custody without signaling.  Once confirmed, the
only successful terminal transition is the guard's atomic RELEASE observation,
which proves exact pidfd-group absence and removes the registry entry in the
same request.
-/

namespace Process.Model.GuardedGroup

inductive Phase where
  | tentative
  | registered
  | closed
deriving BEq, DecidableEq, Repr

inductive Closure where
  | aborted
  | released
deriving BEq, DecidableEq, Repr

/-- Proof-bearing custody state shared by tentative and confirmed handles. -/
structure State where
  private mk ::
  phase : Phase
  guardOwned : Bool
  signalingAllowed : Bool
  closure : Option Closure
  private consistent :
    match phase with
    | .tentative =>
        guardOwned = true ∧ signalingAllowed = false ∧ closure = none
    | .registered =>
        guardOwned = true ∧ signalingAllowed = true ∧ closure = none
    | .closed =>
        guardOwned = false ∧ signalingAllowed = false ∧ closure.isSome = true

namespace State

/-- Constructed only after REGISTER returned an opaque tentative token. -/
def tentative : State := .mk .tentative true false none ⟨rfl, rfl, rfl⟩

def isClosed (state : State) : Bool := state.phase == .closed

def wasReleased (state : State) : Bool := state.closure == some .released

def wasAborted (state : State) : Bool := state.closure == some .aborted

def Invariant (state : State) : Prop :=
  match state.phase with
  | .tentative =>
      state.guardOwned = true ∧ state.signalingAllowed = false ∧
        state.closure = none
  | .registered =>
      state.guardOwned = true ∧ state.signalingAllowed = true ∧
        state.closure = none
  | .closed =>
      state.guardOwned = false ∧ state.signalingAllowed = false ∧
        state.closure.isSome = true

theorem invariant (state : State) : state.Invariant := state.consistent

end State

structure Transition (decisionType : Type) where
  state : State
  decision : decisionType

inductive ConfirmDecision where
  | confirmed
  | alreadyConfirmed
  | alreadyClosed
deriving BEq, DecidableEq, Repr

def acknowledgeConfirm (state : State) : Transition ConfirmDecision :=
  match state.phase with
  | .tentative =>
      ⟨.mk .registered true true none ⟨rfl, rfl, rfl⟩, .confirmed⟩
  | .registered => ⟨state, .alreadyConfirmed⟩
  | .closed => ⟨state, .alreadyClosed⟩

inductive AbortDecision where
  | aborted
  | forbiddenAfterConfirm
  | alreadyClosed
deriving BEq, DecidableEq, Repr

def acknowledgeAbort (state : State) : Transition AbortDecision :=
  match state.phase with
  | .tentative =>
      ⟨.mk .closed false false (some .aborted) ⟨rfl, rfl, rfl⟩, .aborted⟩
  | .registered => ⟨state, .forbiddenAfterConfirm⟩
  | .closed => ⟨state, .alreadyClosed⟩

inductive ReleaseDecision where
  | released
  | forbiddenBeforeConfirm
  | alreadyClosed
deriving BEq, DecidableEq, Repr

def acknowledgeRelease (state : State) : Transition ReleaseDecision :=
  match state.phase with
  | .tentative => ⟨state, .forbiddenBeforeConfirm⟩
  | .registered =>
      ⟨.mk .closed false false (some .released) ⟨rfl, rfl, rfl⟩, .released⟩
  | .closed => ⟨state, .alreadyClosed⟩

/-- Ambiguous transport/protocol results never manufacture custody progress. -/
def preserveOnUncertainty (state : State) : State := state

inductive Command where
  | confirmAcknowledged
  | abortAcknowledged
  | releaseAcknowledged
  | uncertain
deriving BEq, DecidableEq, Repr

inductive Outcome where
  | confirm (decision : ConfirmDecision)
  | abort (decision : AbortDecision)
  | release (decision : ReleaseDecision)
  | uncertainty
deriving BEq, DecidableEq, Repr

def step (state : State) : Command → Transition Outcome
  | .confirmAcknowledged =>
      let result := acknowledgeConfirm state
      ⟨result.state, .confirm result.decision⟩
  | .abortAcknowledged =>
      let result := acknowledgeAbort state
      ⟨result.state, .abort result.decision⟩
  | .releaseAcknowledged =>
      let result := acknowledgeRelease state
      ⟨result.state, .release result.decision⟩
  | .uncertain => ⟨preserveOnUncertainty state, .uncertainty⟩

theorem step_preserves_invariant (state : State) (command : Command) :
    (step state command).state.Invariant :=
  (step state command).state.invariant

theorem uncertainty_preserves_state_and_guard_ownership (state : State) :
    preserveOnUncertainty state = state ∧
      (preserveOnUncertainty state).guardOwned = state.guardOwned :=
  ⟨rfl, rfl⟩

theorem tentative_cannot_release :
    let result := acknowledgeRelease State.tentative
    result.decision = .forbiddenBeforeConfirm ∧
      result.state.phase = .tentative ∧
      result.state.signalingAllowed = false := by
  decide

theorem abort_never_enables_signaling :
    let result := acknowledgeAbort State.tentative
    result.decision = .aborted ∧ result.state.phase = .closed ∧
      result.state.signalingAllowed = false := by
  decide

end Process.Model.GuardedGroup
