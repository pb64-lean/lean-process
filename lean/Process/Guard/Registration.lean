module

public import Process.Model.GuardedGroup
import all Process.Model.GuardedGroup
public import Process.Guard.Client
public import Process.Effect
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

namespace ReleaseEffects

open Process.Effect

/-- Individual serialized guard requests and local scheduling operations. -/
inductive Operation : Type → Type where
  | signal (token : RegistrationToken) (signal : ManagedSignal) :
      Operation (Except Guard.Client.Error Unit)
  | release (token : RegistrationToken) :
      Operation (Guard.Client.Client.CheckedRelease token)
  | beforeProbe : Operation Unit
  | mayRelease : Operation Bool
  | clock : Operation Nat
  | sleep (milliseconds : UInt32) : Operation Unit

def invoke (client : Guard.Client.Client) (beforeProbe : IO Unit) (mayRelease : IO Bool) :
    {α : Type} → Operation α → IO α
  | _, .signal token signal => client.signal token signal
  | _, .release token => client.releaseChecked token
  | _, .beforeProbe => beforeProbe
  | _, .mayRelease => mayRelease
  | _, .clock => IO.monoNanosNow
  | _, .sleep milliseconds => IO.sleep milliseconds

private def waitStep (poll : UInt32) (deadline : Nat) :
    Program Operation (Sum (Except Error Bool) Unit) :=
  .call .clock fun now =>
    if now ≥ deadline then .done (.inl (.ok false))
    else
      -- Round up to the clock granularity of IO.sleep. A late wakeup must
      -- end this phase before starting another RELEASE exchange.
      let remainingMs := (deadline - now + 999_999) / 1_000_000
      .call (.sleep (UInt32.ofNat (min poll.toNat remainingMs))) fun () =>
        .call .clock fun woke =>
          if woke ≥ deadline then .done (.inl (.ok false)) else .done (.inr ())

private theorem waitStep_not_released (poll : UInt32) (deadline : Nat)
    (trace : List (Event Operation)) :
    ¬ Executes (waitStep poll deadline) trace (.inl (.ok true)) := by
  intro execution
  cases execution with
  | call execution =>
    dsimp only at execution
    split at execution
    · cases execution
    · cases execution with
      | call execution =>
        cases execution with
        | call execution =>
          dsimp only at execution
          split at execution <;> cases execution

def step (token : RegistrationToken) (poll : UInt32) (deadline : Nat) (_ : Unit) :
    Program Operation (Sum (Except Error Bool) Unit) :=
  .call .beforeProbe fun () =>
  .call .mayRelease fun permitted =>
    if permitted then
      .call (.release token) fun result =>
        match result.value with
        | .error error => .done (.inl (.error (.guard .release error)))
        | .ok .released => .done (.inl (.ok true))
        | .ok .alive => waitStep poll deadline
    else waitStep poll deadline

def machine (token : RegistrationToken) (poll : UInt32) (deadline : Nat) :
    Machine Operation Unit (Except Error Bool) := ⟨step token poll deadline⟩

def Operation.Releases (token : RegistrationToken) : {α : Type} → Operation α → Prop
  | _, .release actual => actual = token
  | _, _ => False

private theorem waitStep_no_release (token : RegistrationToken) (poll : UInt32) (deadline : Nat) :
    (waitStep poll deadline).All fun operation => ¬ Operation.Releases token operation := by
  unfold waitStep
  refine ⟨?_, ?_⟩
  · intro impossible; cases impossible
  · intro now
    dsimp only
    split
    · trivial
    · refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · intro impossible; cases impossible
      · intro impossible; cases impossible
      · intro woke
        dsimp only
        split <;> trivial

/-- Even a failed or blocking RELEASE invocation requires positive retirement permission. -/
theorem release_invocation_permitted (token : RegistrationToken) (poll : UInt32)
    (deadline : Nat) (trace : List (Event Operation))
    (invocation : InvokesWhere (Operation.Releases token) (step token poll deadline ()) trace) :
    trace = [⟨_, .beforeProbe, ()⟩, ⟨_, .mayRelease, true⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    cases invocation with
    | here impossible => cases impossible
    | step invocation =>
      rename_i tail permitted
      cases permitted with
      | false => exact False.elim (Program.not_invokesWhere _ _
          (waitStep_no_release token poll deadline) _ invocation)
      | true =>
        cases invocation with
        | here _ => rfl
        | step invocation =>
          rename_i tail result
          dsimp only at invocation
          generalize returned : result.value = response at invocation
          cases response with
          | error error => cases invocation
          | ok response =>
            cases response with
            | released => cases invocation
            | alive => exact False.elim (Program.not_invokesWhere _ _
                (waitStep_no_release token poll deadline) _ invocation)

private theorem step_released (token : RegistrationToken) (poll : UInt32)
    (deadline : Nat) (trace : List (Event Operation))
    (execution : Executes (step token poll deadline ()) trace (.inl (.ok true))) :
    ∃ (result : Guard.Client.Client.CheckedRelease token),
      result.value = .ok .released ∧
      trace = [⟨_, .beforeProbe, ()⟩, ⟨_, .mayRelease, true⟩, ⟨_, .release token, result⟩] := by
  cases execution with
  | call execution =>
    cases execution with
    | call execution =>
      rename_i tail permitted
      cases permitted with
      | false => exact False.elim (waitStep_not_released _ _ _ execution)
      | true =>
        cases execution with
        | call execution =>
            rename_i tail result
            dsimp only at execution
            generalize returned : result.value = response at execution
            cases response with
            | error error => cases execution
            | ok response =>
              cases response with
              | released => cases execution; exact ⟨_, returned, rfl⟩
              | alive => exact False.elim (waitStep_not_released _ _ _ execution)

/-- Successful polling ends in an actual RELEASE acknowledgement for this token. -/
theorem success_has_release (token : RegistrationToken) (poll : UInt32)
    (deadline : Nat) (trace : List (Event Operation))
    (execution : (machine token poll deadline).Executes () trace (.ok true)) :
    ∃ descriptor state transaction,
      Executes (Guard.Client.Client.RequestEffects.program descriptor state (.release token))
        transaction (.ok (.release false)) := by
  generalize initial : () = state at execution
  generalize returned : Except.ok true = result at execution
  induction execution with
  | done execution =>
    cases returned
    cases state
    obtain ⟨result, released, _⟩ := step_released token poll deadline _ execution
    exact ⟨result.descriptor, result.acknowledged released⟩
  | next execution rest ih =>
    exact ih (by rfl) returned

/-- Erased operational evidence is retained when subsequent local cleanup retries. -/
abbrev Released (token : RegistrationToken) :=
  { _value : Unit // ∃ poll deadline trace,
    (machine token poll deadline).Executes () trace (.ok true) }

def awaitChecked (client : Guard.Client.Client) (token : RegistrationToken)
    (poll : UInt32) (deadline : Nat) (beforeProbe : IO Unit)
    (mayRelease : IO Bool := pure true) :
    IO (Except Error (Option (Released token))) := do
  let result ← (machine token poll deadline).interpret (invoke client beforeProbe mayRelease) ()
  match returned : result.val with
  | .error error => pure (.error error)
  | .ok false => pure (.ok none)
  | .ok true => pure (.ok (some ⟨(), by
      obtain ⟨trace, execution⟩ := result.property
      exact ⟨poll, deadline, trace, by simpa only [returned] using execution⟩⟩))

end ReleaseEffects

structure Registrar where
  client : Guard.Client.Client
  settings : Settings := {}
  containmentFailure : Error → IO Unit := fun _ => pure ()

private structure Authority where
  client : Guard.Client.Client
  processGroup : ProcessGroupId
  token : RegistrationToken
  registered : Nonempty (Guard.Client.Client.Registered processGroup token)
  settings : Settings
  containmentFailure : Error → IO Unit
  custody : Std.Mutex Model.GuardedGroup.State
  releaseEvidence : Std.Mutex (Option (Σ token, ReleaseEffects.Released token))
  confirmationEvidence : Std.Mutex (Option (Σ token,
    Guard.Client.Client.Acknowledged (.confirm token)))
  abortEvidence : Std.Mutex (Option (Σ token,
    Guard.Client.Client.Acknowledged (.abort token)))

structure TentativeRegistration where
  private mk ::
  private authority : Authority

structure Registration where
  private mk ::
  private authority : Authority
  private confirmed : Nonempty (Guard.Client.Client.Acknowledged (.confirm authority.token))

def ConfirmsAuthority (tentative : TentativeRegistration) (registration : Registration) : Prop :=
  registration.authority = tentative.authority

namespace Registrar

private def isDefinitiveRegisterRejection
    (processGroup : ProcessGroupId) : Guard.Client.Error → Bool
  | .rejected (.register rejectedGroup) _ => rejectedGroup == processGroup
  | _ => false

private def report
    (containmentFailure : Error → IO Unit) (error : Error) : IO Unit := do
  try containmentFailure error catch _ => pure ()

set_option backward.do.legacy true in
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
  -- Allocate the token-independent cell before REGISTER may acquire custody.
  let released ← Std.Mutex.new (none : Option (Σ token, ReleaseEffects.Released token))
  let confirmed ← Std.Mutex.new (none : Option (Σ token,
    Guard.Client.Client.Acknowledged (.confirm token)))
  let aborted ← Std.Mutex.new (none : Option (Σ token,
    Guard.Client.Client.Acknowledged (.abort token)))
  try
    match ← registrar.client.registerChecked processGroup with
    | .ok registered =>
        pure (.ok (.mk {
          client := registrar.client
          processGroup
          token := registered.1
          registered := ⟨registered.2⟩
          settings := registrar.settings
          containmentFailure := registrar.containmentFailure
          custody
          releaseEvidence := released
          confirmationEvidence := confirmed
          abortEvidence := aborted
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

def CustodyCell (tentative : TentativeRegistration)
    (property : Std.Mutex Model.GuardedGroup.State → Prop) : Prop :=
  property tentative.authority.custody

def ReleaseCell (tentative : TentativeRegistration)
    (property : Std.Mutex (Option (Σ token, ReleaseEffects.Released token)) → Prop) : Prop :=
  property tentative.authority.releaseEvidence

def ConfirmationCell (tentative : TentativeRegistration)
    (property : Std.Mutex (Option (Σ token, Guard.Client.Client.Acknowledged (.confirm token))) → Prop) : Prop :=
  property tentative.authority.confirmationEvidence

def AbortCell (tentative : TentativeRegistration)
    (property : Std.Mutex (Option (Σ token, Guard.Client.Client.Acknowledged (.abort token))) → Prop) : Prop :=
  property tentative.authority.abortEvidence

def ClientProperty (tentative : TentativeRegistration)
    (property : Guard.Client.Client → Prop) : Prop :=
  property tentative.authority.client

def processGroup (tentative : TentativeRegistration) : ProcessGroupId :=
  tentative.authority.processGroup

def token (tentative : TentativeRegistration) : RegistrationToken :=
  tentative.authority.token

theorem registration_receipt (tentative : TentativeRegistration) :
    Nonempty (Guard.Client.Client.Registered tentative.processGroup tentative.token) :=
  tentative.authority.registered

private def retainedAbort (authority : Authority) :
    IO (Except Error (Guard.Client.Client.Acknowledged (.abort authority.token))) := do
  match ← authority.abortEvidence.atomically get with
  | some ⟨token, receipt⟩ =>
      if same : token = authority.token then pure (.ok (same ▸ receipt))
      else pure (.error (.actionException authority.processGroup))
  | none => pure (.error (.actionException authority.processGroup))

def snapshot (tentative : TentativeRegistration) : IO Model.GuardedGroup.State :=
  tentative.authority.custody.atomically get

set_option backward.do.legacy true in
/-- Enable signaling only after the caller has completed external revalidation. -/
def confirm (tentative : TentativeRegistration) : IO (Except Error Registration) := do
  let authority := tentative.authority
  let result : Except Error Registration ← authority.custody.atomically do
    let custody ← get
    match custody.phase with
    | .closed => pure (.error (.cannotConfirmAfterClosure authority.processGroup))
    | .registered =>
        match ← (authority.confirmationEvidence.atomically get :
            IO (Option (Σ token, Guard.Client.Client.Acknowledged (.confirm token)))) with
        | some ⟨token, receipt⟩ =>
            if same : token = authority.token then
              pure (.ok (.mk authority ⟨same ▸ receipt⟩))
            else pure (.error (.actionException authority.processGroup))
        | none => pure (.error (.actionException authority.processGroup))
    | .tentative =>
        match ← authority.client.acknowledgeChecked (.confirm authority.token)
            "unexpected CONFIRM response" with
        | .error failure =>
            set (preserveOnUncertainty custody)
            pure (.error (.guard .confirm failure))
        | .ok receipt =>
            (authority.confirmationEvidence.atomically (do
              set (some (Sigma.mk authority.token receipt) :
                Option (Σ token, Guard.Client.Client.Acknowledged (.confirm token)))) : IO Unit)
            let transition := acknowledgeConfirm custody
            set transition.state
            pure (.ok (.mk authority ⟨receipt⟩))
  match result with
  | .error error =>
      if error.requiresContainment then authority.report error
      pure (.error error)
  | .ok registration => pure (.ok registration)

set_option backward.do.legacy true in
/-- Discard tentative custody.  The guard rejects ABORT after confirmation. -/
def abort (tentative : TentativeRegistration) : IO (Except Error Unit) := do
  let authority := tentative.authority
  let result : Except Error Unit ← authority.custody.atomically do
    let custody ← get
    match custody.phase with
    | .closed => pure ((← retainedAbort authority).map fun _ => ())
    | .registered => pure (.error (.cannotAbortAfterConfirm authority.processGroup))
    | .tentative =>
        match ← authority.client.acknowledgeChecked (.abort authority.token)
            "unexpected ABORT response" with
        | .error failure =>
            set (preserveOnUncertainty custody)
            pure (.error (.guard .abort failure))
        | .ok receipt =>
            (authority.abortEvidence.atomically do
              set (some (Sigma.mk authority.token receipt) :
                Option (Σ token, Guard.Client.Client.Acknowledged (.abort token))) : IO Unit)
            let transition := acknowledgeAbort custody
            set transition.state
            pure (.ok ())
  match result with
  | .error error =>
      if error.requiresContainment then authority.report error
      pure (.error error)
  | .ok () => pure (.ok ())

/-- An acknowledged ABORT is retained under the same custody lock as closure. -/
def abortReceipt (tentative : TentativeRegistration) :
    IO (Except Error (Guard.Client.Client.Acknowledged (.abort tentative.token))) :=
  tentative.authority.custody.atomically do
    match (← get).phase with
    | .closed => retainedAbort tentative.authority
    | .tentative | .registered => pure (.error (.actionException tentative.processGroup))

end TentativeRegistration

namespace Registration

def processGroup (registration : Registration) : ProcessGroupId :=
  registration.authority.processGroup

/-- The opaque wire identity retained by this registration. -/
def token (registration : Registration) : RegistrationToken := registration.authority.token

abbrev ReleaseCache := Option (Σ token, ReleaseEffects.Released token)

def CustodyCell (registration : Registration)
    (property : Std.Mutex Model.GuardedGroup.State → Prop) : Prop :=
  property registration.authority.custody

def ReleaseCell (registration : Registration)
    (property : Std.Mutex ReleaseCache → Prop) : Prop :=
  property registration.authority.releaseEvidence

def ClientProperty (registration : Registration)
    (property : Guard.Client.Client → Prop) : Prop :=
  property registration.authority.client

def ContainmentHook (registration : Registration)
    (property : (Error → IO Unit) → Prop) : Prop :=
  property registration.authority.containmentFailure

def snapshot (registration : Registration) : IO Model.GuardedGroup.State :=
  registration.authority.custody.atomically get

private def withConfirmedBody (registration : Registration) (action : IO α) :
    Std.AtomicT Model.GuardedGroup.State IO (Except Error α) := do
  match (← get).phase with
  | .tentative => pure (.error (.cannotOperateBeforeConfirm registration.processGroup))
  | .closed => pure (.error (.alreadyReleased registration.processGroup))
  | .registered => pure (.ok (← action))

/-- Run while confirmed custody is retained. The action must not reacquire this registration. -/
def withConfirmedCustody (registration : Registration) (action : IO α) : IO (Except Error α) :=
  registration.authority.custody.atomically (withConfirmedBody registration action)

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

private def awaitReleased
    (registration : Registration) (timeout : Timeout)
    (beforeProbe : IO Unit := pure ()) (mayRelease : IO Bool := pure true) :
    IO (Except Error (Option (ReleaseEffects.Released registration.authority.token))) := do
  let start ← IO.monoNanosNow
  ReleaseEffects.awaitChecked registration.authority.client registration.authority.token
    (UInt32.ofNat registration.authority.settings.pollInterval.milliseconds)
    (start + timeout.milliseconds * 1_000_000) beforeProbe mayRelease

private def terminateRegistered
    (registration : Registration) (beforeProbe : IO Unit) (mayRelease : IO Bool := pure true) :
    IO (Except Error (ReleaseEffects.Released registration.authority.token)) := do
  match ← registration.signal .term with
  | .error error => pure (.error error)
  | .ok () =>
      match ← registration.awaitReleased
          registration.authority.settings.termTimeout beforeProbe mayRelease with
      | .error error => pure (.error error)
      | .ok (some receipt) => pure (.ok receipt)
      | .ok none =>
          match ← registration.signal .kill with
          | .error error => pure (.error error)
          | .ok () =>
              match ← registration.awaitReleased
                  registration.authority.settings.killTimeout beforeProbe mayRelease with
              | .error error => pure (.error error)
              | .ok (some receipt) => pure (.ok receipt)
              | .ok none =>
                  pure (.error (.remainedAlive registration.processGroup))

private def killAfterRootExit
    (registration : Registration) :
    IO (Except Error (ReleaseEffects.Released registration.authority.token)) := do
  match ← registration.signal .kill with
  | .error error => pure (.error error)
  | .ok () =>
      match ← registration.awaitReleased
          registration.authority.settings.killTimeout with
      | .error error => pure (.error error)
      | .ok (some receipt) => pure (.ok receipt)
      | .ok none => pure (.error (.remainedAlive registration.processGroup))

private def retainedRelease (authority : Authority) :
    IO (Except Error (ReleaseEffects.Released authority.token)) := do
  match ← authority.releaseEvidence.atomically get with
  | none => pure (.error (.actionException authority.processGroup))
  | some ⟨token, receipt⟩ =>
      if same : token = authority.token then
        pure (.ok (same ▸ receipt))
      else pure (.error (.actionException authority.processGroup))

private def finishBody
    (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token))) :
    Std.AtomicT Model.GuardedGroup.State IO (Except Error Unit) := do
  let authority := registration.authority
  let custody ← get
  match custody.phase with
  | .tentative => pure (.error (.cannotOperateBeforeConfirm authority.processGroup))
  | .closed => pure ((← retainedRelease authority).map fun _ => ())
  | .registered =>
      let actionResult : Except Error (ReleaseEffects.Released authority.token) ←
        try action
        catch _ => pure (.error (.actionException authority.processGroup))
      match actionResult with
      | .error error =>
          set (preserveOnUncertainty custody)
          pure (.error error)
      | .ok receipt =>
          (authority.releaseEvidence.atomically do
            set (some (Sigma.mk authority.token receipt) : ReleaseCache) : IO Unit)
          let transition := acknowledgeRelease custody
          set transition.state
          pure (.ok ())

def ReadsRelease (registration : Registration)
    (semantics : Process.Effect.MonadSemantics IO world) (before : world)
    (returned : Except Error (ReleaseEffects.Released registration.token)) (after : world) : Prop :=
  semantics.execute (retainedRelease registration.authority) before returned after

def ExecutesFinishBody (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT Model.GuardedGroup.State IO)
      (world × Model.GuardedGroup.State)) (before : world × Model.GuardedGroup.State)
    (returned : Except Error Unit) (after : world × Model.GuardedGroup.State) : Prop :=
  semantics.execute (finishBody registration action) before returned after

set_option backward.do.legacy true in
private def finishReleased
    (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token))) :
    IO (Except Error Unit) := do
  let authority := registration.authority
  let result ← authority.custody.atomically (finishBody registration action)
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

def Finishes (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (semantics : Process.Effect.MonadSemantics IO world) (before : world)
    (returned : Except Error Unit) (after : world) : Prop :=
  semantics.execute (finishReleased registration action) before returned after

def terminate (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased (registration.terminateRegistered (pure ()))

def terminateObservingRoot
    (registration : Registration) (observeRootExit : IO Unit) :
    IO (Except Error Unit) :=
  registration.finishReleased
    (registration.terminateRegistered observeRootExit)

/-- Managed roots must be reaped before an absence observation may release custody. -/
def terminateObservingRootReady
    (registration : Registration) (observeRootExit : IO Unit) (rootReaped : IO Bool) :
    IO (Except Error Unit) :=
  registration.finishReleased
    (registration.terminateRegistered observeRootExit rootReaped)

/-- Atomically prove exact group absence and release guard custody, without signal. -/
def proveAbsent (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased do
    match ← ReleaseEffects.awaitChecked registration.authority.client
        registration.authority.token 0 0 (pure ()) with
    | .error error => pure (.error error)
    | .ok (some receipt) => pure (.ok receipt)
    | .ok none => pure (.error (.remainedAlive registration.processGroup))

def cleanupAfterRootExit (registration : Registration) : IO (Except Error Unit) :=
  registration.finishReleased registration.killAfterRootExit

/-- RELEASE already removed the registry entry; close is a local idempotent check. -/
def close (registration : Registration) : IO (Except Error Unit) := do
  let custody ← registration.snapshot
  match custody.phase with
  | .closed => pure ((← retainedRelease registration.authority).map fun _ => ())
  | .tentative => pure (.error (.cannotOperateBeforeConfirm registration.processGroup))
  | .registered => pure (.error (.remainedAlive registration.processGroup))

/-- Confirmation and registration refer to the same immutable token and group. -/
theorem registration_and_confirmation (registration : Registration) :
    Nonempty (Guard.Client.Client.Registered registration.processGroup registration.token) ∧
    Nonempty (Guard.Client.Client.Acknowledged (.confirm registration.token)) :=
  ⟨registration.authority.registered, registration.confirmed⟩

private def receiptBody (registration : Registration) :
    Std.AtomicT Model.GuardedGroup.State IO (Except Error (ReleaseEffects.Released registration.token)) := do
    let custody ← get
    match custody.phase with
    | .closed => retainedRelease registration.authority
    | .tentative => pure (.error (.cannotOperateBeforeConfirm registration.processGroup))
    | .registered => pure (.error (.remainedAlive registration.processGroup))

def ExecutesReceiptBody (registration : Registration)
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT Model.GuardedGroup.State IO)
      (world × Model.GuardedGroup.State)) (before : world × Model.GuardedGroup.State)
    (returned : Except Error (ReleaseEffects.Released registration.token))
    (after : world × Model.GuardedGroup.State) : Prop :=
  semantics.execute (receiptBody registration) before returned after

/-- Cached successful RELEASE evidence, checked against this exact authority. -/
def releaseReceipt (registration : Registration) :
    IO (Except Error (ReleaseEffects.Released registration.token)) :=
  registration.authority.custody.atomically (receiptBody registration)

end Registration

end Process.Guard.Registration
