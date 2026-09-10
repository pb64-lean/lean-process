import Process.Model.GuardedGroup
import Lean.Elab.Tactic.Decide

/-! Pure custody traces for staged guarded process groups. -/

namespace Process.Test.GuardedGroup

open Process.Model.GuardedGroup

private def confirmReleaseTrace : Bool := Id.run do
  let tentative := State.tentative
  if tentative.phase != .tentative || !tentative.guardOwned ||
      tentative.signalingAllowed then
    return false

  let forbidden := acknowledgeRelease tentative
  if forbidden.decision != .forbiddenBeforeConfirm ||
      forbidden.state.phase != .tentative then
    return false

  let confirmed := acknowledgeConfirm forbidden.state
  if confirmed.decision != .confirmed || confirmed.state.phase != .registered ||
      !confirmed.state.guardOwned || !confirmed.state.signalingAllowed then
    return false

  let released := acknowledgeRelease confirmed.state
  return released.decision == .released && released.state.phase == .closed &&
    !released.state.guardOwned && !released.state.signalingAllowed &&
    released.state.wasReleased && released.state.isClosed

private def abortTrace : Bool := Id.run do
  let uncertain := step State.tentative .uncertain
  if uncertain.state.phase != .tentative || uncertain.state.signalingAllowed then
    return false
  let aborted := acknowledgeAbort uncertain.state
  return aborted.decision == .aborted && aborted.state.phase == .closed &&
    aborted.state.wasAborted && !aborted.state.signalingAllowed

theorem release_requires_confirmation : confirmReleaseTrace = true := by
  native_decide

theorem tentative_abort_never_enables_signaling : abortTrace = true := by
  native_decide

end Process.Test.GuardedGroup

def main : IO Unit := pure ()
