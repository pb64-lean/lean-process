module

public import Process.Model.GuardedGroup
import all Process.Model.GuardedGroup
public import Process.Guard.Client
public import Std.Sync.Mutex

public section

/-!
# Staged guarded process-group registrar

`Registrar.prepare` creates a tentative, non-signaling guard registration.
The caller must revalidate its own exact process identity before invoking
`TentativeRegistration.confirm`.  A failed revalidation invokes `abort`, which
can only discard the tentative pidfd and can never signal it.  Confirmed
registrations terminate through pidfd-only SIGNAL and atomic RELEASE requests.
-/

namespace Process.Guard.Registration

open ProcessGuard
open Process.Guard.Client
open Process.Model.GuardedGroup

def defaultTermTimeoutMs : Nat := 5_000
def defaultKillTimeoutMs : Nat := 5_000
def defaultPollIntervalMs : Nat := 20

structure Timeout where
  private mk ::
  milliseconds : Nat
  private positive : milliseconds > 0
  private bounded : milliseconds ≤ ProcessGuard.maxTimeoutMs
deriving Repr

namespace Timeout

def ofNat? (milliseconds : Nat) : Option Timeout :=
  if positive : milliseconds > 0 then
    if bounded : milliseconds ≤ ProcessGuard.maxTimeoutMs then
      some (.mk milliseconds positive bounded)
    else none
  else none

def termDefault : Timeout := .mk defaultTermTimeoutMs (by decide) (by decide)
def killDefault : Timeout := .mk defaultKillTimeoutMs (by decide) (by decide)
def pollDefault : Timeout := .mk defaultPollIntervalMs (by decide) (by decide)

theorem is_positive (timeout : Timeout) : timeout.milliseconds > 0 := timeout.positive
theorem is_bounded (timeout : Timeout) :
    timeout.milliseconds ≤ ProcessGuard.maxTimeoutMs := timeout.bounded

end Timeout

structure Settings where
  termTimeout : Timeout := .termDefault
  killTimeout : Timeout := .killDefault
  pollInterval : Timeout := .pollDefault
deriving Repr

inductive Action where
  | register
  | confirm
  | abort
  | signal (signal : ManagedSignal)
  | release
deriving BEq, DecidableEq, Repr

inductive Error where
  | guard (action : Action) (error : Guard.Client.Error)
  | cannotConfirmAfterClosure (processGroup : ProcessGroupId)
  | cannotAbortAfterConfirm (processGroup : ProcessGroupId)
  | cannotOperateBeforeConfirm (processGroup : ProcessGroupId)
  | alreadyReleased (processGroup : ProcessGroupId)
  | remainedAlive (processGroup : ProcessGroupId)
  | actionException (processGroup : ProcessGroupId)
deriving BEq, Repr

namespace Error

private def actionName : Action → String
  | .register => "REGISTER"
  | .confirm => "CONFIRM"
  | .abort => "ABORT"
  | .signal signal => s!"SIGNAL {signal}"
  | .release => "RELEASE"

def render : Error → String
  | .guard action error => s!"process guard {actionName action} failed: {error}"
  | .cannotConfirmAfterClosure processGroup =>
      s!"process group {processGroup} cannot be confirmed after closure"
  | .cannotAbortAfterConfirm processGroup =>
      s!"process group {processGroup} cannot be aborted after confirmation"
  | .cannotOperateBeforeConfirm processGroup =>
      s!"process group {processGroup} cannot be signaled or released before confirmation"
  | .alreadyReleased processGroup =>
      s!"process group {processGroup} is already released"
  | .remainedAlive processGroup =>
      s!"process group {processGroup} remained alive after bounded termination"
  | .actionException processGroup =>
      s!"process-group {processGroup} cleanup action raised unexpectedly"

instance : ToString Error where toString := render

def requiresContainment : Error → Bool
  | .guard _ _ | .remainedAlive _ | .actionException _ => true
  | .cannotConfirmAfterClosure _ | .cannotAbortAfterConfirm _
  | .cannotOperateBeforeConfirm _ | .alreadyReleased _ => false

end Error

structure Registrar where
  client : Guard.Client.Client
  settings : Settings := {}
  containmentFailure : Error → IO Unit := fun _ => pure ()

private structure Authority where
  client : Guard.Client.Client
  processGroup : ProcessGroupId
  token : RegistrationToken
  settings : Settings
  containmentFailure : Error → IO Unit
  custody : Std.Mutex Model.GuardedGroup.State

structure TentativeRegistration where
  private mk ::
  private authority : Authority

structure Registration where
  private mk ::
  private authority : Authority

namespace Registrar

private def isDefinitiveRegisterRejection
    (processGroup : ProcessGroupId) : Guard.Client.Error → Bool
  | .rejected (.register rejectedGroup) _ => rejectedGroup == processGroup
  | _ => false

private def report
    (containmentFailure : Error → IO Unit) (error : Error) : IO Unit := do
  try containmentFailure error catch _ => pure ()

/--
Bind an exact leader pidfd in tentative guard custody.  This operation never
enables signaling; callers must revalidate their external identity before
`confirm`.
-/
def prepare
    (registrar : Registrar) (processGroup : ProcessGroupId) :
    IO (Except Error TentativeRegistration) := do
  -- Allocate every fallible local resource before REGISTER can create guard
  -- custody.  If cancellation lands after an acknowledged response but before
  -- publication, closing the channel forces the guard to discard its still-
  -- tentative pidfd without signaling.
  let custody ← Std.Mutex.new Model.GuardedGroup.State.tentative
  try
    match ← registrar.client.register processGroup with
    | .ok token =>
        pure (.ok (.mk {
          client := registrar.client
          processGroup
          token
          settings := registrar.settings
          containmentFailure := registrar.containmentFailure
          custody
        }))
    | .error failure =>
        let error := Error.guard .register failure
        unless isDefinitiveRegisterRejection processGroup failure do
          report registrar.containmentFailure error
        pure (.error error)
  catch exception =>
    discard <| registrar.client.close
    throw exception

end Registrar

namespace Authority

private def report (authority : Authority) (error : Error) : IO Unit := do
  try authority.containmentFailure error catch _ => pure ()

end Authority

namespace TentativeRegistration

def processGroup (tentative : TentativeRegistration) : ProcessGroupId :=
  tentative.authority.processGroup

def snapshot (tentative : TentativeRegistration) : IO Model.GuardedGroup.State :=
  tentative.authority.custody.atomically get

/-- Enable signaling only after the caller has completed external revalidation. -/
def confirm (tentative : TentativeRegistration) : IO (Except Error Registration) := do
  let authority := tentative.authority
  let result : Except Error Registration ← authority.custody.atomically do
    let custody ← get
    match custody.phase with
    | .closed => pure (.error (.cannotConfirmAfterClosure authority.processGroup))
    | .registered => pure (.ok (.mk authority))
    | .tentative =>
        match ← authority.client.confirm authority.token with
        | .error failure =>
            set (preserveOnUncertainty custody)
            pure (.error (.guard .confirm failure))
        | .ok () =>
            let transition := acknowledgeConfirm custody
            set transition.state
            pure (.ok (.mk authority))
  match result with
  | .error error =>
      if error.requiresContainment then authority.report error
      pure (.error error)
  | .ok registration => pure (.ok registration)

/-- Discard tentative custody.  The guard rejects ABORT after confirmation. -/
def abort (tentative : TentativeRegistration) : IO (Except Error Unit) := do
  let authority := tentative.authority
  let result : Except Error Unit ← authority.custody.atomically do
    let custody ← get
    match custody.phase with
    | .closed => pure (.ok ())
    | .registered => pure (.error (.cannotAbortAfterConfirm authority.processGroup))
    | .tentative =>
        match ← authority.client.abort authority.token with
        | .error failure =>
            set (preserveOnUncertainty custody)
            pure (.error (.guard .abort failure))
        | .ok () =>
            let transition := acknowledgeAbort custody
            set transition.state
            pure (.ok ())
  match result with
  | .error error =>
      if error.requiresContainment then authority.report error
      pure (.error error)
  | .ok () => pure (.ok ())

end TentativeRegistration

namespace Registration

def processGroup (registration : Registration) : ProcessGroupId :=
  registration.authority.processGroup

def snapshot (registration : Registration) : IO Model.GuardedGroup.State :=
  registration.authority.custody.atomically get

private def signal
    (registration : Registration) (signal : ManagedSignal) :
    IO (Except Error Unit) := do
  let authority := registration.authority
  match ← authority.client.signal authority.token signal with
  | .ok () => pure (.ok ())
  | .error error => pure (.error (.guard (.signal signal) error))

private def release (registration : Registration) :
    IO (Except Error Guard.Client.Client.ReleaseResult) := do
  let authority := registration.authority
  match ← authority.client.release authority.token with
  | .ok result => pure (.ok result)
  | .error error => pure (.error (.guard .release error))

private partial def awaitReleasedUntil
    (registration : Registration) (beforeProbe : IO Unit)
    (deadlineNanos : Nat) : IO (Except Error Bool) := do
  beforeProbe
  match ← registration.release with
  | .error error => pure (.error error)
  | .ok .released => pure (.ok true)
  | .ok .alive =>
      let now ← IO.monoNanosNow
      if now ≥ deadlineNanos then
        pure (.ok false)
      else
        IO.sleep (UInt32.ofNat registration.authority.settings.pollInterval.milliseconds)
        registration.awaitReleasedUntil beforeProbe deadlineNanos

private def awaitReleased
    (registration : Registration) (timeout : Timeout)
    (beforeProbe : IO Unit := pure ()) : IO (Except Error Bool) := do
  let start ← IO.monoNanosNow
  registration.awaitReleasedUntil beforeProbe
    (start + timeout.milliseconds * 1_000_000)

private def terminateRegistered
    (registration : Registration) (beforeProbe : IO Unit) :
    IO (Except Error Unit) := do
  match ← registration.signal .term with
  | .error error => pure (.error error)
  | .ok () =>
      match ← registration.awaitReleased
          registration.authority.settings.termTimeout beforeProbe with
      | .error error => pure (.error error)
      | .ok true => pure (.ok ())
      | .ok false =>
          match ← registration.signal .kill with
          | .error error => pure (.error error)
          | .ok () =>
              match ← registration.awaitReleased
                  registration.authority.settings.killTimeout beforeProbe with
              | .error error => pure (.error error)
              | .ok true => pure (.ok ())
              | .ok false =>
                  pure (.error (.remainedAlive registration.processGroup))

private def killAfterRootExit
    (registration : Registration) : IO (Except Error Unit) := do
  match ← registration.signal .kill with
  | .error error => pure (.error error)
  | .ok () =>
      match ← registration.awaitReleased
          registration.authority.settings.killTimeout with
      | .error error => pure (.error error)
      | .ok true => pure (.ok ())
      | .ok false => pure (.error (.remainedAlive registration.processGroup))

private def finishReleased
    (registration : Registration) (action : IO (Except Error Unit)) :
    IO (Except Error Unit) := do
  let authority := registration.authority
  let result : Except Error Unit ← authority.custody.atomically do
    let custody ← get
    match custody.phase with
    | .tentative => pure (.error (.cannotOperateBeforeConfirm authority.processGroup))
    | .closed => pure (.ok ())
    | .registered =>
        let actionResult : Except Error Unit ←
          try action
          catch _ => pure (.error (.actionException authority.processGroup))
        match actionResult with
        | .error error =>
            set (preserveOnUncertainty custody)
            pure (.error error)
        | .ok () =>
            let transition := acknowledgeRelease custody
            set transition.state
            pure (.ok ())
  match result with
  | .error error =>
      if let .actionException _ := error then
        -- A callback/runtime exception leaves the wire effect uncertain.
        -- Terminalize the shared guard channel so the guard owns containment
        -- while local proof-carrying state continues to retain custody.
        discard <| authority.client.close
      if error.requiresContainment then authority.report error
      pure (.error error)
  | .ok () => pure (.ok ())

def terminate (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased (registration.terminateRegistered (pure ()))

def terminateObservingRoot
    (registration : Registration) (observeRootExit : IO Unit) :
    IO (Except Error Unit) :=
  registration.finishReleased
    (registration.terminateRegistered observeRootExit)

/-- Atomically prove exact group absence and release guard custody, without signal. -/
def proveAbsent (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased do
    match ← registration.release with
    | .error error => pure (.error error)
    | .ok .released => pure (.ok ())
    | .ok .alive => pure (.error (.remainedAlive registration.processGroup))

def cleanupAfterRootExit (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased registration.killAfterRootExit

/-- RELEASE already removed the registry entry; close is a local idempotent check. -/
def close (registration : Registration) : IO (Except Error Unit) := do
  let custody ← registration.snapshot
  match custody.phase with
  | .closed => pure (.ok ())
  | .tentative => pure (.error (.cannotOperateBeforeConfirm registration.processGroup))
  | .registered => pure (.error (.remainedAlive registration.processGroup))

end Registration

end Process.Guard.Registration
