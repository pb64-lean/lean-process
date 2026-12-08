module

public import Process.RegistrationEpoch
public import Process.ConfirmationSource
import all Process.ConfirmationSource
import all Process.Guard.Registration

public section

namespace Process.AbortCacheSource

open Process.Effect Process.Model.GuardedGroup Process.Guard.Registration

abbrev Cache := RegistrationEpoch.AbortCache

inductive Operation (tentative : TentativeRegistration) : Type → Type where
  | current : Operation tentative State
  | cached : Operation tentative (Except Error (Guard.Client.Client.Acknowledged (.abort tentative.token)))
  | request : Operation tentative (Except Guard.Client.Error (Guard.Client.Client.Acknowledged (.abort tentative.token)))
  | publish (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token)) : Operation tentative Unit
  | retain (state : State) : Operation tentative Unit

def program (tentative : TentativeRegistration) : Program (Operation tentative) (Except Error Unit) :=
  .call .current fun custody =>
    match custody.phase with
    | .closed => .call .cached fun cached => .done (cached.map fun _ => ())
    | .registered => .done (.error (.cannotAbortAfterConfirm tentative.processGroup))
    | .tentative => .call .request fun aborted =>
        match aborted with
        | .error failure => .call (.retain (preserveOnUncertainty custody)) fun () =>
            .done (.error (.guard .abort failure))
        | .ok receipt => .call (.publish receipt) fun () =>
            .call (.retain (acknowledgeAbort custody).state) fun () => .done (.ok ())

def invoke (tentative : TentativeRegistration) : Operation tentative α → Std.AtomicT State IO α
  | .current => get
  | .cached => (TentativeRegistration.retainedAbort tentative.authority :
      IO (Except Error (Guard.Client.Client.Acknowledged (.abort tentative.token))))
  | .request => tentative.authority.client.acknowledgeChecked (.abort tentative.token) "unexpected ABORT response"
  | .publish receipt =>
      (tentative.authority.abortEvidence.atomically (set (some ⟨tentative.token, receipt⟩ : Cache)) : IO Unit)
  | .retain state => set state

def body (tentative : TentativeRegistration) : Std.AtomicT State IO (Except Error Unit) :=
  ConfirmationSource.runProgram (invoke tentative) (program tentative)

set_option backward.do.legacy true in
def sourceAbort (tentative : TentativeRegistration) : IO (Except Error Unit) := do
  let result ← tentative.authority.custody.atomically (body tentative)
  match result with
  | .error error =>
      if error.requiresContainment then tentative.authority.report error
      pure (.error error)
  | .ok () => pure (.ok ())

theorem source_is_abort (tentative : TentativeRegistration) : sourceAbort tentative = tentative.abort := by
  unfold sourceAbort TentativeRegistration.abort
  congr 1
  congr 1
  unfold body program ConfirmationSource.runProgram invoke
  congr 1
  funext custody
  cases phase : custody.phase <;> simp only [phase, ConfirmationSource.runProgram]
  · congr 1
    funext result
    cases result <;> simp only [ConfirmationSource.runProgram] <;> rfl
  · rfl
  · rfl

theorem body_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (tentative : TentativeRegistration) (before after : world × State)
    (progressed : prefixMemory.atomic.progress (body tentative) before after) :
    Program.Prefix (program tentative) memory.atomic prefixMemory.atomic (invoke tentative) before after :=
  ConfirmationSource.runProgram_prefix memory.atomic prefixMemory.atomic (invoke tentative) (program tentative) before after progressed

def Operation.Publishes (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token)) : Operation tentative α → Prop
  | .publish actual => actual = receipt
  | _ => False

theorem publication_requires_acknowledgement (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (tentative : TentativeRegistration)
    (before atCall : world × State) (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token))
    (trace : List (Event (Operation tentative)))
    (called : InvokesWhere (Operation.Publishes receipt) (program tentative) trace)
    (observed : Observes (fun first operation result last =>
      memory.atomic.execute (invoke tentative operation) first result last) before trace atCall) :
    before.2.phase = .tentative ∧ tentative.ClientProperty (fun client => io.execute
      (client.acknowledgeChecked (.abort tentative.token) "unexpected ABORT response")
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
      · cases remaining with
        | here impossible => cases impossible
        | step remaining => cases remaining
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

structure PublicationCall (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (tentative : TentativeRegistration) where
  receipt : Guard.Client.Client.Acknowledged (.abort tentative.token)
  before : world × State
  invokedAt : world × State
  storeAt : world × State
  trace : List (Event (Operation tentative))
  source : prefixCustody.atomic.progress (body tentative) before storeAt
  invocation : InvokesWhere (Operation.Publishes receipt) (program tentative) trace
  observations : Observes (fun first operation result last =>
    custody.atomic.execute (invoke tentative operation) first result last) before trace invokedAt
  publishing : tentative.AbortCell fun mutex => partialIO.progress
    (mutex.atomically (set (some ⟨tentative.token, receipt⟩ : Cache))) invokedAt.1 storeAt.1

structure PublicationScope (world : Type) (tentative : TentativeRegistration) where
  covers : world → world → Prop
  caller : world × State → Prop

/-- The latest visible store is linked to its actual enclosing source prefix,
including stores whose wrapper subsequently fails or remains active. -/
structure NativeStoreOrigin (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration)
    (scope : PublicationScope world tentative) (ordered : world → world → Prop) : Prop where
  latest : ∀ allocationBefore initialized current stored,
    tentative.AbortCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized) →
    scope.covers initialized current → tentative.AbortCell (fun mutex => cache.contents mutex current stored) →
    stored = none ∨ ∃ (call : PublicationCall io partialIO custody prefixCustody tentative) (previous : Cache),
      scope.caller call.before ∧ stored = some ⟨tentative.token, call.receipt⟩ ∧
      tentative.AbortCell (fun mutex => cache.enter mutex call.invokedAt.1 call.storeAt.1) ∧
      cache.atomic.execute (set (some ⟨tentative.token, call.receipt⟩ : Cache))
        (call.storeAt.1, previous) PUnit.unit (call.storeAt.1, stored) ∧ ordered call.invokedAt.1 current

theorem cached_abort_has_source_request (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (custody : Memory.Boundary State world io)
    (prefixCustody : Memory.PrefixBoundary State world io custody partialIO)
    (cache : Memory.Boundary Cache world io) (tentative : TentativeRegistration)
    (scope : PublicationScope world tentative) (ordered : world → world → Prop)
    (native : NativeStoreOrigin io partialIO custody prefixCustody cache tentative scope ordered)
    (allocationBefore initialized current : world) (stored : Σ token, Guard.Client.Client.Acknowledged (.abort token))
    (allocated : tentative.AbortCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Cache))) allocationBefore mutex initialized))
    (covered : scope.covers initialized current)
    (contents : tentative.AbortCell (fun mutex => cache.contents mutex current (some stored))) :
    stored.1 = tentative.token ∧ ∃ call : PublicationCall io partialIO custody prefixCustody tentative,
      scope.caller call.before ∧ call.before.2.phase = .tentative ∧
      tentative.ClientProperty (fun client => io.execute
        (client.acknowledgeChecked (.abort tentative.token) "unexpected ABORT response")
        call.before.1 (.ok call.receipt) call.invokedAt.1) ∧ ordered call.invokedAt.1 current := by
  rcases native.latest allocationBefore initialized current (some stored) allocated covered contents with
    impossible | ⟨call, previous, caller, exactValue, entered, written, later⟩
  · cases impossible
  · have sameToken := congrArg (fun value : Cache => value.map Sigma.fst) exactValue
    simp only [Option.map_some, Option.some.injEq] at sameToken
    have acknowledged := publication_requires_acknowledgement io custody tentative call.before call.invokedAt
      call.receipt call.trace call.invocation call.observations
    exact ⟨sameToken, call, caller, acknowledged.1, acknowledged.2, later⟩

end Process.AbortCacheSource
