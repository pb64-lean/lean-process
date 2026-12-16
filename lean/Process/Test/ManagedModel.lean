import Process.Model.Managed
import Lean.Elab.Tactic.Decide

namespace Process.Test.ManagedModel

open Process.Model.Managed

private def run (commands : List Command) : State :=
  commands.foldl (fun state command => (step state command).state) State.prepared

def released : State := run [
  .childSpawned, .readyPidMatched, .registerAcknowledged,
  .gateWriteAcknowledged
]

def completed : State := run [
  .childSpawned, .readyPidMatched, .registerAcknowledged,
  .gateWriteAcknowledged, .rootExitObserved,
  .groupAbsenceAndCustodyReleaseAcknowledged,
  .registrationCloseAcknowledged, .pumpsDrained
]

def custodyReleased : State := run [
  .childSpawned, .readyPidMatched, .registerAcknowledged,
  .gateWriteAcknowledged, .rootExitObserved,
  .groupAbsenceAndCustodyReleaseAcknowledged
]

example : released.phase = .released := by native_decide
example : released.logsSecured = true := by native_decide
example : released.readyPidMatches = true := by native_decide
example : released.guardRegistered = true := by native_decide
example : released.gateReleased = true := by native_decide

example : completed.phase = .closed := by native_decide
example : completed.groupAbsenceProved = true := by native_decide
example : completed.pumpsAreDrained = true := by native_decide
example : completed.guardCustodyReleased = true := by native_decide
example : completed.registrationHandleClosed = true := by native_decide
example : completed.logsOpen = false := by native_decide

/-- External RELEASE and local handle closure are separate custody facts. -/
example :
    custodyReleased.phase = .groupAbsent ∧
    custodyReleased.guardRegistered = false ∧
    custodyReleased.guardCustodyReleased = true ∧
    custodyReleased.registrationHandleClosed = false := by
  native_decide

/-- Local registration close cannot cross the positive-absence boundary. -/
example :
    let transition := step released .registrationCloseAcknowledged
    transition.decision = .forbidden ∧ transition.state.phase = .released := by
  native_decide

/-- Pump completion cannot be published before the local handle is closed. -/
example :
    let transition := step custodyReleased .pumpsDrained
    transition.decision = .forbidden ∧ transition.state.phase = .groupAbsent := by
  native_decide

/-- Once ambiguous, even an otherwise legal event cannot advance custody. -/
example :
    let uncertain := (step released .uncertainty).state
    let transition := step uncertain .rootExitObserved
    uncertain.uncertain = true ∧ transition.decision = .forbidden ∧
      transition.state.phase = .released ∧ transition.state.uncertain = true := by
  native_decide

example :
    let interrupted := step released (waitFailure true)
    interrupted.decision = .retryWait ∧ interrupted.state.uncertain = false ∧
      (step interrupted.state .rootExitObserved).state.phase = .rootExited ∧
      (step released (waitFailure false)).state.uncertain = true := by
  decide

end Process.Test.ManagedModel

def main : IO Unit := pure ()
