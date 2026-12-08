module

public import Process.RegistrationEpoch
import all Process.Guard.Registration
import all Process.Effect

public section

namespace Process.ConfirmationSource

open Process.Effect Process.Model.GuardedGroup Process.Guard.Registration

abbrev Cache := Option (Σ token, Guard.Client.Client.Acknowledged (.confirm token))

private def runProgram [Monad m] (invoke : ∀ {β}, Op β → m β) : Program Op α → m α
  | .done value => pure value
  | .call operation next => do
      let result ← invoke operation
      runProgram invoke (next result)

private theorem runProgram_prefix [Monad m] (semantics : MonadSemantics m world)
    (partialSemantics : PrefixSemantics m semantics) (invoke : ∀ {β}, Op β → m β)
    (program : Program Op α) (before after : world)
    (progressed : partialSemantics.progress (runProgram invoke program) before after) :
    Program.Prefix program semantics partialSemantics invoke before after := by
  induction program generalizing before after with
  | done value =>
    have same := partialSemantics.pure_inv progressed
    cases same
    exact .completed [] value .done .nil
  | call operation next ih =>
    rcases partialSemantics.bind_inv progressed with active | ⟨middle, result, called, continued⟩
    · exact .invoking [] operation before .here .nil active
    · cases ih result middle after continued with
      | completed trace returned executed observed =>
        exact .completed (⟨_, operation, result⟩ :: trace) returned (.call executed) (.cons called observed)
      | invoking trace current atCall invoked observed active =>
        exact .invoking (⟨_, operation, result⟩ :: trace) current atCall (.step invoked) (.cons called observed) active

inductive Operation (tentative : TentativeRegistration) : Type → Type where
  | current : Operation tentative State
  | cached : Operation tentative Cache
  | request : Operation tentative (Except Guard.Client.Error
      (Guard.Client.Client.Acknowledged (.confirm tentative.token)))
  | publish (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token)) : Operation tentative Unit
  | retain (state : State) : Operation tentative Unit

def program (tentative : TentativeRegistration) : Program (Operation tentative) (Except Error Registration) :=
  .call .current fun custody =>
    match custody.phase with
    | .closed => .done (.error (.cannotConfirmAfterClosure tentative.processGroup))
    | .registered => .call .cached fun cached =>
        match cached with
        | some ⟨token, receipt⟩ =>
            if same : token = tentative.authority.token then
              .done (.ok (.mk tentative.authority ⟨same ▸ receipt⟩))
            else .done (.error (.actionException tentative.processGroup))
        | none => .done (.error (.actionException tentative.processGroup))
    | .tentative => .call .request fun confirmed =>
        match confirmed with
        | .error failure => .call (.retain (preserveOnUncertainty custody)) fun () =>
            .done (.error (.guard .confirm failure))
        | .ok receipt => .call (.publish receipt) fun () =>
            .call (.retain (acknowledgeConfirm custody).state) fun () =>
              .done (.ok (.mk tentative.authority ⟨receipt⟩))

def invoke (tentative : TentativeRegistration) : Operation tentative α → Std.AtomicT State IO α
  | .current => get
  | .cached => (tentative.authority.confirmationEvidence.atomically get : IO Cache)
  | .request => tentative.authority.client.acknowledgeChecked
      (.confirm tentative.token) "unexpected CONFIRM response"
  | .publish receipt =>
      (tentative.authority.confirmationEvidence.atomically (set (some ⟨tentative.token, receipt⟩ : Cache)) : IO Unit)
  | .retain state => set state

def body (tentative : TentativeRegistration) : Std.AtomicT State IO (Except Error Registration) :=
  runProgram (invoke tentative) (program tentative)

set_option backward.do.legacy true in
def sourceConfirm (tentative : TentativeRegistration) : IO (Except Error Registration) := do
  let result ← tentative.authority.custody.atomically (body tentative)
  match result with
  | .error error =>
      if error.requiresContainment then tentative.authority.report error
      pure (.error error)
  | .ok registration => pure (.ok registration)

theorem source_is_confirm (tentative : TentativeRegistration) : sourceConfirm tentative = tentative.confirm := by
  unfold sourceConfirm TentativeRegistration.confirm
  congr 1
  congr 1
  unfold body program runProgram invoke
  congr 1
  funext custody
  cases phase : custody.phase <;> simp only [phase, runProgram]
  · congr 1
    funext result
    cases result <;> simp only [runProgram] <;> rfl
  · congr 1
    funext cached
    cases cached with
    | none => rfl
    | some cached => cases cached; dsimp only; split <;> rfl
  · rfl

theorem body_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (tentative : TentativeRegistration) (before after : world × State)
    (progressed : prefixMemory.atomic.progress (body tentative) before after) :
    Program.Prefix (program tentative) memory.atomic prefixMemory.atomic (invoke tentative) before after :=
  runProgram_prefix memory.atomic prefixMemory.atomic (invoke tentative) (program tentative) before after progressed

def Operation.Publishes (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token)) :
    Operation tentative α → Prop
  | .publish actual => actual = receipt
  | _ => False

theorem publication_requires_acknowledgement (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (tentative : TentativeRegistration)
    (before atCall : world × State) (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token))
    (trace : List (Event (Operation tentative)))
    (called : InvokesWhere (Operation.Publishes receipt) (program tentative) trace)
    (observed : Observes (fun first operation result last =>
      memory.atomic.execute (invoke tentative operation) first result last) before trace atCall) :
    before.2.phase = .tentative ∧ tentative.ClientProperty (fun client => io.execute
      (client.acknowledgeChecked (.confirm tentative.token) "unexpected CONFIRM response")
      before.1 (.ok receipt) atCall.1) := by
  cases called with
  | here impossible => cases impossible
  | step remaining =>
    rename_i state
    cases observed with
    | cons read observed =>
      obtain ⟨same, unchanged⟩ := memory.get_inv read
      cases unchanged
      subst state
      dsimp only at remaining
      split at remaining
      · cases remaining
      · cases remaining with
        | here impossible => cases impossible
        | step remaining =>
          dsimp only at remaining
          split at remaining
          · split at remaining <;> cases remaining
          · cases remaining
      · rename_i tentativePhase
        cases remaining with
        | here impossible => cases impossible
        | step remaining =>
          cases observed with
          | cons acknowledged observed =>
            dsimp only at remaining
            split at remaining
            · cases remaining with
              | here impossible => cases impossible
              | step remaining => cases remaining
            · cases remaining with
              | here sameReceipt =>
                cases sameReceipt
                cases observed
                exact ⟨tentativePhase, (memory.lift_inv acknowledged).2⟩
              | step remaining => cases remaining with
                | here impossible => cases impossible
                | step remaining => cases remaining

def Publishing (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (tentative : TentativeRegistration) (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token))
    (before after : world) : Prop :=
  tentative.ConfirmationCell fun mutex => partialIO.progress
    (mutex.atomically (set (some ⟨tentative.token, receipt⟩ : Cache))) before after

structure PublicationCall (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (tentative : TentativeRegistration) where
  receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token)
  before : world × State
  invokedAt : world × State
  storeAt : world × State
  trace : List (Event (Operation tentative))
  source : prefixCustody.atomic.progress (body tentative) before storeAt
  invocation : InvokesWhere (Operation.Publishes receipt) (program tentative) trace
  observations : Observes (fun first operation result last =>
    custody.atomic.execute (invoke tentative operation) first result last) before trace invokedAt
  publishing : Publishing io partialIO tentative receipt invokedAt.1 storeAt.1

structure PublicationScope (world : Type) (tentative : TentativeRegistration) where
  covers : world → world → Prop
  caller : world × State → Prop

structure NativeStoreOrigin (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration)
    (scope : PublicationScope world tentative) (ordered : world → world → Prop) : Prop where
  latest : ∀ allocationBefore initialized current stored,
    tentative.ConfirmationCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized) →
    scope.covers initialized current → tentative.ConfirmationCell (fun mutex => cache.contents mutex current stored) →
    stored = none ∨ ∃ (call : PublicationCall io partialIO custody prefixCustody tentative) (previous : Cache),
      scope.caller call.before ∧ stored = some ⟨tentative.token, call.receipt⟩ ∧
      tentative.ConfirmationCell (fun mutex => cache.enter mutex call.invokedAt.1 call.storeAt.1) ∧
      cache.atomic.execute (set (some ⟨tentative.token, call.receipt⟩ : Cache))
        (call.storeAt.1, previous) PUnit.unit (call.storeAt.1, stored) ∧
      ordered call.invokedAt.1 current

structure Control (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration) where
  scope : PublicationScope world tentative
  ordered : world → world → Prop
  native : NativeStoreOrigin io partialIO custody prefixCustody cache tentative scope ordered
  covered : ∀ allocationBefore initialized current stored,
    tentative.ConfirmationCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized) →
    tentative.ConfirmationCell (fun mutex => cache.contents mutex current (some stored)) →
    scope.covers initialized current

theorem cached_confirmation_has_source_request (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration)
    (scope : PublicationScope world tentative) (ordered : world → world → Prop)
    (native : NativeStoreOrigin io partialIO custody prefixCustody cache tentative scope ordered)
    (allocationBefore initialized current : world) (stored : Σ token, Guard.Client.Client.Acknowledged (.confirm token))
    (allocated : tentative.ConfirmationCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized))
    (covered : scope.covers initialized current)
    (contents : tentative.ConfirmationCell (fun mutex => cache.contents mutex current (some stored))) :
    stored.1 = tentative.token ∧ ∃ call : PublicationCall io partialIO custody prefixCustody tentative,
      scope.caller call.before ∧ call.before.2.phase = .tentative ∧
      tentative.ClientProperty (fun client => io.execute
        (client.acknowledgeChecked (.confirm tentative.token) "unexpected CONFIRM response")
        call.before.1 (.ok call.receipt) call.invokedAt.1) ∧ ordered call.invokedAt.1 current := by
  rcases native.latest allocationBefore initialized current (some stored) allocated covered contents with
    impossible | ⟨call, previous, caller, exactValue, entered, written, later⟩
  · cases impossible
  · have sameToken := congrArg (fun value : Cache => value.map Sigma.fst) exactValue
    simp only [Option.map_some, Option.some.injEq] at sameToken
    have acknowledged := publication_requires_acknowledgement io custody tentative call.before call.invokedAt
      call.receipt call.trace call.invocation call.observations
    exact ⟨sameToken, call, caller, acknowledged.1, acknowledged.2, later⟩

def Cached (io : MonadSemantics IO world) (tentative : TentativeRegistration)
    (before after : world) : Prop :=
  ∃ receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token),
    tentative.ConfirmationCell fun mutex =>
      io.execute (mutex.atomically get) before (some ⟨tentative.token, receipt⟩) after

def Fresh (io : MonadSemantics IO world) (tentative : TentativeRegistration)
    (before after : world) : Prop :=
  ∃ (acknowledgedAt : world) (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token)),
    tentative.ClientProperty (fun client => io.execute
      (client.acknowledgeChecked (.confirm tentative.token) "unexpected CONFIRM response")
      before (.ok receipt) acknowledgedAt) ∧
    tentative.ConfirmationCell (fun mutex => io.execute
      (mutex.atomically (set (some ⟨tentative.token, receipt⟩ : Cache))) acknowledgedAt () after)

theorem confirm_has_native_source (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (tentative : TentativeRegistration)
    (registration : Registration) (before after : world)
    (execution : io.execute tentative.confirm before (.ok registration) after) :
    ConfirmsAuthority tentative registration ∧ tentative.CustodyCell (fun mutex =>
      ∃ (first last : world) (initial final : State),
        memory.enter mutex before first ∧ memory.leave mutex last after ∧
        memory.contents mutex first initial ∧ memory.contents mutex last final ∧
        ((initial.phase = .registered ∧ Cached io tentative first last) ∨
          (initial.phase = .tentative ∧ Fresh io tentative first last))) := by
  refine ⟨RegistrationEpoch.confirm_preserves_authority io memory tentative registration before after execution, ?_⟩
  obtain ⟨finishedAt, result, ran, returned⟩ := io.bind_inv execution
  cases result with
  | error error =>
    dsimp only at returned
    split at returned <;>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv returned <;>
      cases (io.pure_inv impossible).1
  | ok result =>
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    cases unchanged
    obtain ⟨first, last, initial, final, entered, left, initialContents, finalContents, ran⟩ := memory.lock_inv ran
    refine ⟨first, last, initial, final, entered, left, initialContents, finalContents, ?_⟩
    obtain ⟨readAt, state, read, continued⟩ := memory.atomic.bind_inv ran
    obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    subst state
    dsimp only at continued
    split at continued
    · cases (memory.atomic.pure_inv continued).1
    · rename_i registered
      obtain ⟨cachedAt, cached, read, returned⟩ := memory.atomic.bind_inv continued
      have read := (memory.lift_inv read).2
      cases cached with
      | none => cases (memory.atomic.pure_inv returned).1
      | some cached =>
        rcases cached with ⟨token, receipt⟩
        dsimp only at returned
        split at returned
        · rename_i sameToken
          obtain ⟨_, unchanged⟩ := memory.atomic.pure_inv returned
          cases unchanged
          subst token
          exact .inl ⟨registered, receipt, read⟩
        · cases (memory.atomic.pure_inv returned).1
    · rename_i tentativePhase
      obtain ⟨acknowledgedAt, acknowledged, acknowledgedIO, continued⟩ := memory.atomic.bind_inv continued
      have acknowledgedIO := (memory.lift_inv acknowledgedIO).2
      cases acknowledged with
      | error error =>
        obtain ⟨_, _, _, impossible⟩ := memory.atomic.bind_inv continued
        cases (memory.atomic.pure_inv impossible).1
      | ok receipt =>
        obtain ⟨publishedAt, ignored, published, continued⟩ := memory.atomic.bind_inv continued
        have published := (memory.lift_inv published).2
        obtain ⟨setAt, _, written, returned⟩ := memory.atomic.bind_inv continued
        have stateWritten := memory.set_inv written
        obtain ⟨_, unchanged⟩ := memory.atomic.pure_inv returned
        cases unchanged
        have sameWorld := congrArg Prod.fst stateWritten
        dsimp only at sameWorld
        rw [sameWorld]
        cases ignored
        exact .inr ⟨tentativePhase, acknowledgedAt.1, receipt, acknowledgedIO, published⟩

theorem confirm_has_actual_request (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration)
    (scope : PublicationScope world tentative) (ordered : world → world → Prop)
    (native : NativeStoreOrigin io partialIO custody prefixCustody cache tentative scope ordered)
    (allocationBefore initialized : world)
    (allocated : tentative.ConfirmationCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized))
    (covered : ∀ current stored, tentative.ConfirmationCell (fun mutex => cache.contents mutex current (some stored)) →
      scope.covers initialized current)
    (registration : Registration) (before after : world)
    (execution : io.execute tentative.confirm before (.ok registration) after) :
    ConfirmsAuthority tentative registration ∧
      ∃ (requestAt acknowledgedAt : world) (receipt : Guard.Client.Client.Acknowledged (.confirm tentative.token)),
        tentative.ClientProperty (fun client => io.execute
          (client.acknowledgeChecked (.confirm tentative.token) "unexpected CONFIRM response")
          requestAt (.ok receipt) acknowledgedAt) := by
  obtain ⟨same, first, last, initial, final, entered, left, initialContents, finalContents, source⟩ :=
    confirm_has_native_source io custody tentative registration before after execution
  refine ⟨same, ?_⟩
  rcases source with ⟨registered, receipt, read⟩ | ⟨tentativePhase, acknowledgedAt, receipt, request, published⟩
  · obtain ⟨cacheFirst, cacheLast, cacheInitial, cacheFinal, _, _, contents, _, read⟩ := cache.lock_inv read
    obtain ⟨sameValue, unchanged⟩ := cache.get_inv read
    cases unchanged
    dsimp only at sameValue
    rw [← sameValue] at contents
    obtain ⟨_, call, _, _, request, _⟩ := cached_confirmation_has_source_request io partialIO custody prefixCustody
      cache tentative scope ordered native allocationBefore initialized cacheFirst ⟨tentative.token, receipt⟩
      allocated (covered cacheFirst _ contents) contents
    exact ⟨call.before.1, call.invokedAt.1, call.receipt, request⟩
  · exact ⟨first, acknowledgedAt, receipt, request⟩

end Process.ConfirmationSource
