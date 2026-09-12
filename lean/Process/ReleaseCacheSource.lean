module

public import Process.RegistrationEpoch
import all Process.RegistrationEpoch
import all Process.Guard.Registration
import all Process.Model.GuardedGroup

public section

namespace Process.ReleaseCacheSource

open Process.Effect Process.Guard.Registration Process.RegistrationEpoch
open ProcessGuard Process.Model.GuardedGroup Process.Settlement

inductive Action where
  | terminate (beforeProbe : IO Unit) (mayRelease : IO Bool)
  | afterRootExit
  | proveAbsent

def Action.mayRelease : Action → IO Bool
  | .terminate _ mayRelease => mayRelease
  | .afterRootExit | .proveAbsent => pure true

def Action.invoke (registration : Registration) : Action → IO (Except Error (ReleaseEffects.Released registration.token))
  | .terminate beforeProbe mayRelease => registration.terminateRegistered beforeProbe mayRelease
  | .afterRootExit => registration.killAfterRootExit
  | .proveAbsent => do
    match ← ReleaseEffects.awaitChecked registration.authority.client registration.authority.token 0 0 (pure ()) with
    | .error error => pure (.error error)
    | .ok (some receipt) => pure (.ok receipt)
    | .ok none => pure (.error (.remainedAlive registration.processGroup))

def Action.Finishes (io : MonadSemantics IO world) (registration : Registration) (action : Action)
    (before : world) (returned : Except Error Unit) (after : world) : Prop :=
  registration.Finishes (action.invoke registration) io before returned after

theorem terminate_source (io : MonadSemantics IO world) (registration : Registration)
    (before after : world) (returned : Except Error Unit)
    (executed : io.execute registration.terminate before returned after) :
    Action.Finishes io registration (.terminate (pure ()) (pure true)) before returned after := executed

theorem terminate_observing_source (io : MonadSemantics IO world) (registration : Registration)
    (beforeProbe : IO Unit) (before after : world) (returned : Except Error Unit)
    (executed : io.execute (registration.terminateObservingRoot beforeProbe) before returned after) :
    Action.Finishes io registration (.terminate beforeProbe (pure true)) before returned after := executed

theorem terminate_ready_source (io : MonadSemantics IO world) (registration : Registration)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) (before after : world) (returned : Except Error Unit)
    (executed : io.execute (registration.terminateObservingRootReady beforeProbe mayRelease) before returned after) :
    Action.Finishes io registration (.terminate beforeProbe mayRelease) before returned after := executed

theorem cleanup_source (io : MonadSemantics IO world) (registration : Registration)
    (before after : world) (returned : Except Error Unit)
    (executed : io.execute registration.cleanupAfterRootExit before returned after) :
    Action.Finishes io registration .afterRootExit before returned after := executed

theorem absence_source (io : MonadSemantics IO world) (registration : Registration)
    (before after : world) (returned : Except Error Unit)
    (executed : io.execute registration.proveAbsent before returned after) :
    Action.Finishes io registration .proveAbsent before returned after := executed

theorem action_success_has_release (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (registration : Registration) (action : Action) (before after : world)
    (receipt : ReleaseEffects.Released registration.token)
    (executed : io.execute (action.invoke registration) before (.ok receipt) after) :
    ReleaseInvocation io registration action.mayRelease after := by
  cases action with
  | terminate beforeProbe mayRelease =>
    exact terminate_registered_provenance io runtime registration beforeProbe mayRelease before after receipt executed
  | afterRootExit =>
    obtain ⟨signaledAt, signaled, signal, continued⟩ := io.bind_inv executed
    cases signaled with
    | error error => cases (io.pure_inv continued).1
    | ok ignored =>
      cases ignored
      obtain ⟨releasedAt, result, released, returned⟩ := io.bind_inv continued
      cases result with
      | error error => cases (io.pure_inv returned).1
      | ok receipt =>
        cases receipt with
        | none => cases (io.pure_inv returned).1
        | some receipt =>
          cases (io.pure_inv returned).2
          exact await_released_provenance io runtime registration registration.authority.settings.killTimeout
            (pure ()) (pure true) signaledAt after receipt released
  | proveAbsent =>
    obtain ⟨releasedAt, result, released, returned⟩ := io.bind_inv executed
    cases result with
    | error error => cases (io.pure_inv returned).1
    | ok receipt =>
      cases receipt with
      | none => cases (io.pure_inv returned).1
      | some receipt =>
        cases (io.pure_inv returned).2
        obtain ⟨permittedAt, releaseAt, checked, permitted, ran, success⟩ := await_release_io_provenance io runtime
          registration.authority.client registration.token 0 0 (pure ()) (pure true) before after receipt released
        exact ⟨permittedAt, releaseAt, checked, permitted, success, ran⟩

theorem successful_finish_publishes_source_release (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (custody : Memory.Boundary State world io)
    (cache : Memory.Boundary Registration.ReleaseCache world io)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (action : Action) (before after : world × State)
    (executed : registration.ExecutesFinishBody (action.invoke registration) custody.atomic before (.ok ()) after) :
    (before.2.phase = .closed ∧ after.2 = before.2 ∧
      ∃ receipt, registration.ReadsRelease io before.1 (.ok receipt) after.1) ∨
    (before.2.phase = .registered ∧ after.2 = (acknowledgeRelease before.2).state ∧
      ∃ (releasedAt publishedAt : world) (receipt : ReleaseEffects.Released registration.token),
        ReleaseInvocation io registration action.mayRelease releasedAt ∧
        registration.ReleaseCell (fun mutex => cache.enter mutex releasedAt publishedAt ∧
          cache.leave mutex publishedAt after.1 ∧
          cache.contents mutex publishedAt (some ⟨registration.token, receipt⟩))) := by
  rcases finish_body_cached_or_fresh io custody cache catching registration (action.invoke registration)
      before after executed with cached | ⟨registered, final, releasedAt, first, last, receipt, ran, unchanged, published⟩
  · exact .inl cached
  · cases unchanged
    exact .inr ⟨registered, final, releasedAt, first, receipt,
      action_success_has_release io runtime registration action before.1 releasedAt receipt ran, published⟩

def Action.FinishProgresses (io : MonadSemantics IO world)
    (custody : Memory.Boundary State world io) (partialIO : PrefixSemantics IO io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (registration : Registration) (action : Action) (before after : world × State) : Prop :=
  prefixCustody.atomic.progress (Registration.finishBody registration (action.invoke registration)) before after

def ReadsReleasePrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (registration : Registration) (before after : world) : Prop :=
  partialIO.progress (Registration.retainedRelease registration.authority) before after

def PublishProgresses (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (registration : Registration) (receipt : ReleaseEffects.Released registration.token)
    (before after : world) : Prop :=
  registration.ReleaseCell (fun mutex => partialIO.progress
    (mutex.atomically (set (some ⟨registration.token, receipt⟩ : Registration.ReleaseCache))) before after)

def Published (io : MonadSemantics IO world) (registration : Registration)
    (receipt : ReleaseEffects.Released registration.token) (before after : world) : Prop :=
  registration.ReleaseCell (fun mutex => io.execute
    (mutex.atomically (set (some ⟨registration.token, receipt⟩ : Registration.ReleaseCache))) before () after)

inductive FinishPrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (registration : Registration) (action : Action) (before after : world × State) : Prop where
  | unchanged : after.1 = before.1 → FinishPrefix io partialIO registration action before after
  | reading : ReadsReleasePrefix io partialIO registration before.1 after.1 →
      FinishPrefix io partialIO registration action before after
  | acting : partialIO.progress (action.invoke registration) before.1 after.1 →
      FinishPrefix io partialIO registration action before after
  | publishing (receipt : ReleaseEffects.Released registration.token) (releasedAt : world) :
      io.execute (action.invoke registration) before.1 (.ok receipt) releasedAt →
      PublishProgresses io partialIO registration receipt releasedAt after.1 →
      FinishPrefix io partialIO registration action before after
  | published (receipt : ReleaseEffects.Released registration.token) (releasedAt : world) :
      io.execute (action.invoke registration) before.1 (.ok receipt) releasedAt →
      Published io registration receipt releasedAt after.1 →
      FinishPrefix io partialIO registration action before after

private theorem set_return_keeps_world (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io) (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (before after : world × State) (next : State) (value : α)
    (progressed : prefixCustody.atomic.progress (do set next; pure value) before after) : after.1 = before.1 := by
  rcases prefixCustody.atomic.bind_inv progressed with writing | ⟨writtenAt, result, written, returned⟩
  · exact prefixCustody.set_inv writing
  · have same := custody.set_inv written
    have done := prefixCustody.atomic.pure_inv returned
    rw [done, same]

private theorem caught_action_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io) (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT State IO) custody.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT State IO) custody.atomic prefixCustody.atomic exceptions)
    (action : IO α) (fallback : α) (before after : world × State)
    (progressed : prefixCustody.atomic.progress (tryCatch (liftM action) (fun _ => pure fallback)) before after) :
    partialIO.progress action before.1 after.1 := by
  rcases catching.catch_inv progressed with acting | ⟨failedAt, error, failed, returned⟩
  · exact prefixCustody.lift_inv acting
  · have same := prefixCustody.atomic.pure_inv returned
    cases same
    exact prefixCustody.lift_inv (catching.failed failed)

theorem finish_prefix_source (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io) (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT State IO) custody.atomic)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (prefixCatching : PrefixCatchBoundary (Std.AtomicT State IO) custody.atomic prefixCustody.atomic exceptions)
    (registration : Registration) (action : Action) (before after : world × State)
    (progressed : action.FinishProgresses io custody partialIO prefixCustody registration before after) :
    FinishPrefix io partialIO registration action before after := by
  rcases prefixCustody.atomic.bind_inv progressed with reading | ⟨readAt, cached, read, continued⟩
  · exact .unchanged (congrArg Prod.fst (prefixCustody.get_inv reading))
  · obtain ⟨cachedSame, readSame⟩ := custody.get_inv read
    cases readSame
    split at continued
    · exact .unchanged (congrArg Prod.fst (prefixCustody.atomic.pure_inv continued))
    · rcases prefixCustody.atomic.bind_inv continued with reading | ⟨readAt, receipt, read, returned⟩
      · exact .reading (prefixCustody.lift_inv reading)
      · have same := prefixCustody.atomic.pure_inv returned
        cases same
        exact .reading (partialIO.returned (custody.lift_inv read).2)
    · rcases prefixCustody.atomic.bind_inv continued with acting | ⟨actionAt, result, acted, continued⟩
      · exact .acting (caught_action_prefix io partialIO custody prefixCustody exceptions prefixCatching
          (action.invoke registration) _ before after acting)
      · cases result with
        | error error =>
          have sameWorld := set_return_keeps_world io partialIO custody prefixCustody _ _ _ _ continued
          have active := caught_action_prefix io partialIO custody prefixCustody exceptions prefixCatching
            (action.invoke registration) _ before actionAt (prefixCustody.atomic.returned acted)
          exact .acting (sameWorld ▸ active)
        | ok receipt =>
          have actual := catch_error_success custody.atomic catching _ _ _ _ _ acted
          obtain ⟨sameCell, actual⟩ := custody.lift_inv actual
          rcases prefixCustody.atomic.bind_inv continued with publishing | ⟨publishedAt, result, published, remaining⟩
          · exact .publishing receipt actionAt.1 actual (prefixCustody.lift_inv publishing)
          · cases result
            have sameWorld := set_return_keeps_world io partialIO custody prefixCustody _ _ _ _ remaining
            exact .published receipt actionAt.1 actual (sameWorld ▸ (custody.lift_inv published).2)

inductive Operation (registration : Registration) : Type → Type where
  | readState : Operation registration State
  | readReceipt : Operation registration (Except Error (ReleaseEffects.Released registration.token))
  | perform : Operation registration (Except Error (ReleaseEffects.Released registration.token))
  | publish (receipt : ReleaseEffects.Released registration.token) : Operation registration Unit
  | setState (state : State) : Operation registration PUnit

def Operation.invoke (registration : Registration) (action : Action) :
    Operation registration α → Std.AtomicT State IO α
  | .readState => get
  | .readReceipt => liftM (Registration.retainedRelease registration.authority)
  | .perform => try liftM (action.invoke registration)
      catch _ => pure (.error (.actionException registration.processGroup))
  | .publish receipt => liftM (registration.authority.releaseEvidence.atomically
      (set (some ⟨registration.token, receipt⟩ : Registration.ReleaseCache)) : IO Unit)
  | .setState state => set state

def program (registration : Registration) : Program (Operation registration) (Except Error Unit) :=
  .call .readState fun state =>
    match state.phase with
    | .tentative => .done (.error (.cannotOperateBeforeConfirm registration.processGroup))
    | .closed => .call .readReceipt fun receipt => .done (receipt.map fun _ => ())
    | .registered => .call .perform fun result =>
      match result with
      | .error error => .call (.setState (preserveOnUncertainty state)) fun _ => .done (.error error)
      | .ok receipt => .call (.publish receipt) fun _ =>
        .call (.setState (acknowledgeRelease state).state) fun _ => .done (.ok ())

def interpret [Monad m] (invoke : ∀ {α}, Op α → m α) : Program Op β → m β
  | .done result => pure result
  | .call operation next => do
      let result ← invoke operation
      interpret invoke (next result)

theorem interpreter_is_finish_body (semantics : MonadSemantics (Std.AtomicT State IO) (world × State))
    (registration : Registration) (action : Action) (before after : world × State) (result : Except Error Unit) :
    registration.ExecutesFinishBody (action.invoke registration) semantics before result after ↔
      semantics.execute (interpret (Operation.invoke registration action) (program registration))
        before result after := by
  have source : interpret (Operation.invoke registration action) (program registration) =
      Registration.finishBody registration (action.invoke registration) := by
    unfold program interpret Registration.finishBody
    congr 1
    funext state
    dsimp only
    cases phase : state.phase <;> simp only [interpret, Operation.invoke] <;> try rfl
    apply congrArg (fun next : Except Error (ReleaseEffects.Released registration.token) →
      Std.AtomicT State IO (Except Error Unit) => Operation.invoke registration action .perform >>= next)
    funext result
    cases result <;> rfl
  rw [source]
  exact Iff.rfl

def Operation.Publishes (receipt : ReleaseEffects.Released registration.token) : Operation registration α → Prop
  | .publish actual => actual = receipt
  | _ => False

theorem publication_invocation_requires_success (io : MonadSemantics IO world)
    (custody : Memory.Boundary State world io)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (action : Action)
    (before after : world × State) (receipt : ReleaseEffects.Released registration.token)
    (trace : List (Event (Operation registration)))
    (invoked : InvokesWhere (Operation.Publishes receipt) (program registration) trace)
    (observed : Observes (fun {α} first (operation : Operation registration α) result last =>
      custody.atomic.execute (operation.invoke registration action) first result last) before trace after) :
    before.2.phase = .registered ∧
      io.execute (action.invoke registration) before.1 (.ok receipt) after.1 := by
  cases invoked with
  | here impossible => cases impossible
  | step remaining =>
    cases observed with
    | cons read observed =>
      obtain ⟨same, unchanged⟩ := custody.get_inv read
      cases unchanged
      dsimp only at remaining
      split at remaining
      · cases remaining
      · cases remaining with
        | here impossible => cases impossible
        | step impossible => cases impossible
      · rename_i registered
        cases remaining with
        | here impossible => cases impossible
        | step remaining =>
          cases observed with
          | cons acted observed =>
            dsimp only at remaining
            split at remaining
            · cases remaining with
              | here impossible => cases impossible
              | step impossible => cases impossible
            · cases remaining with
              | here sameReceipt =>
                cases sameReceipt
                cases observed
                have actual := catch_error_success custody.atomic catching _ _ _ _ _ acted
                exact ⟨same ▸ registered, (custody.lift_inv actual).2⟩
              | step remaining =>
                cases remaining with
                | here impossible => cases impossible
                | step impossible => cases impossible

/-- A live source call may publish its receipt before the caller exits or fails. -/
structure PublicationCall (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (registration : Registration) where
  action : Action
  receipt : ReleaseEffects.Released registration.token
  before : world × State
  invokedAt : world × State
  storeAt : world × State
  trace : List (Event (Operation registration))
  source : action.FinishProgresses io custody partialIO prefixCustody registration before storeAt
  invocation : InvokesWhere (Operation.Publishes receipt) (program registration) trace
  observations : Observes (fun {α} first (operation : Operation registration α) result last =>
    custody.atomic.execute (operation.invoke registration action) first result last) before trace invokedAt
  publishing : PublishProgresses io partialIO registration receipt invokedAt.1 storeAt.1

theorem PublicationCall.release_invocation (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.LoopBoundary io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration)
    (call : PublicationCall io partialIO custody prefixCustody registration) :
    ReleaseInvocation io registration call.action.mayRelease call.invokedAt.1 := by
  have success := publication_invocation_requires_success io custody catching registration call.action
    call.before call.invokedAt call.receipt call.trace call.invocation call.observations
  exact action_success_has_release io runtime registration call.action call.before.1 call.invokedAt.1
    call.receipt success.2

/-- Scope describes the admitted callers of one freshly allocated private cache. -/
structure PublicationScope (world : Type) (registration : Registration) where
  covers : world → world → Prop
  caller : Action → world × State → Prop

/-- Native store provenance links the latest visible value to its enclosing
source call and exact mutex write. It supplies no property of a receipt. -/
structure NativeStoreOrigin (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Registration.ReleaseCache world io)
    (registration : Registration) (scope : PublicationScope world registration)
    (ordered : world → world → Prop) : Prop where
  latest : ∀ allocationBefore initialized current stored,
    registration.ReleaseCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized) →
    scope.covers initialized current → registration.ReleaseCell (fun mutex => cache.contents mutex current stored) →
    stored = none ∨ ∃ (call : PublicationCall io partialIO custody prefixCustody registration)
      (previous : Registration.ReleaseCache),
      scope.caller call.action call.before ∧ stored = some ⟨registration.token, call.receipt⟩ ∧
      registration.ReleaseCell (fun mutex => cache.enter mutex call.invokedAt.1 call.storeAt.1) ∧
      cache.atomic.execute (set (some ⟨registration.token, call.receipt⟩ : Registration.ReleaseCache))
        (call.storeAt.1, previous) PUnit.unit (call.storeAt.1, stored) ∧
      ordered call.invokedAt.1 current

theorem observed_receipt_has_source_release (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.LoopBoundary io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (cache : Memory.Boundary Registration.ReleaseCache world io)
    (registration : Registration) (scope : PublicationScope world registration)
    (ordered : world → world → Prop)
    (native : NativeStoreOrigin io partialIO custody prefixCustody cache registration scope ordered)
    (allocationBefore initialized current : world) (stored : Σ token, ReleaseEffects.Released token)
    (allocated : registration.ReleaseCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized))
    (covered : scope.covers initialized current)
    (contents : registration.ReleaseCell (fun mutex => cache.contents mutex current (some stored))) :
    stored.1 = registration.token ∧
      ∃ call : PublicationCall io partialIO custody prefixCustody registration,
        scope.caller call.action call.before ∧
        ReleaseInvocation io registration call.action.mayRelease call.invokedAt.1 ∧
        ordered call.invokedAt.1 current := by
  rcases native.latest allocationBefore initialized current (some stored) allocated covered contents with
    impossible | ⟨call, previous, caller, exactValue, entered, written, later⟩
  · cases impossible
  · have sameToken := congrArg (fun value : Registration.ReleaseCache => value.map Sigma.fst) exactValue
    simp only [Option.map_some, Option.some.injEq] at sameToken
    exact ⟨sameToken, call, caller,
      call.release_invocation io partialIO runtime custody prefixCustody catching registration, later⟩

end Process.ReleaseCacheSource
