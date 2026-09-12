module

public import Process.SessionOrigins
public import Process.SessionBufferBounds
import all Process.SessionOrigins
import all Process.SessionScript
import all ProcessGuard.Posix
import all ProcessGuard.Replies
import all ProcessGuard.CustodyEffects
import all ProcessGuard.ControlEffects
import all Process.Channel

public section

namespace Process.SessionResidual

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

/-- Interpreter reductions contain no native or auxiliary action. -/
inductive Silent : Script α → Script α → Prop where
  | refl : Silent source source
  | step : Script.Reduce first middle → Silent middle last → Silent first last

theorem Silent.single (step : Script.Reduce first last) : Silent first last := .step step .refl

theorem Silent.trans (first : Silent initial middle) (last : Silent middle final) : Silent initial final := by
  induction first with
  | refl => exact last
  | step reduced remaining ih => exact .step reduced (ih last)

theorem Silent.bind (next : α → Script β) (silent : Silent first last) :
    Silent (.bind first next) (.bind last next) := by
  induction silent with
  | refl => exact .refl
  | step reduced remaining ih => exact .step (.bindAction reduced) ih

theorem Silent.context (context : Script.Context α β) (silent : Silent first last) :
    Silent (context.plug first) (context.plug last) := by
  induction context with
  | hole => exact silent
  | bind inner next ih => exact ih.bind next

theorem Silent.history (io : MonadSemantics IO world) (state : world) (silent : Silent first last) :
    Script.History io first state last state := by
  induction silent with
  | refl => exact .initial
  | step reduced remaining ih =>
    exact (Script.History.next .initial (.reduce reduced)).append io _ _ _ _ _ _ ih

theorem program_empty_silent {Op : Type → Type} (invoke : ∀ {γ}, Op γ → Script γ)
    (source : Program Op α) (value : α) (completed : Executes source [] value) :
    Silent (.program source invoke) (.pure ⟨value, [], completed⟩) := by
  cases completed
  exact .single (.programDone _ _)

theorem program_last_call_history (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) {Op : Type → Type}
    (invoke : ∀ {γ}, Op γ → Script γ)
    (source : Program Op α) (trace : List (Event Op)) (operation : Op β)
    (invoked : Process.Effect.Invokes source trace operation) (result : β) (value : α)
    (completed : Executes source (trace ++ [⟨β, operation, result⟩]) value)
    (before calledAt : world)
    (observed : Observes (fun before operation result after =>
      io.execute (invoke operation).interpret before result after) before trace calledAt) :
    ∃ context : Script.Context β {value : α // ∃ trace, Executes source trace value},
      Script.History io (.program source invoke) before (context.plug (invoke operation)) calledAt ∧
      Silent (context.plug (.pure result)) (.pure ⟨value, _, completed⟩) := by
  induction invoked generalizing before calledAt with
  | here =>
    cases observed
    cases completed with
    | call completed =>
      refine ⟨.bind .hole (programContinuation _ _ invoke),
        .next .initial (.reduce (.programCall _ _ invoke)), ?_⟩
      exact .step (.bindPure _ _)
        ((program_empty_silent invoke _ _ completed).bind _ |>.trans (.single (.bindPure _ _)))
  | @step γ next tail operation first returned invoked ih =>
    cases observed with
    | cons executed observed =>
      cases completed with
      | call completed =>
        obtain ⟨context, history, silent⟩ := ih completed _ _ observed
        have prior := Script.interpret_history io runtime (invoke first) _ _ returned executed
        have expanded : Script.History io (.program (.call first next) invoke) before
            (.bind (invoke first) (programContinuation first next invoke)) before :=
          .next .initial (.reduce (.programCall first next invoke))
        have ran := expanded.append io _ _ _ _ _ _
          (prior.bind io _ _ (programContinuation first next invoke) _ _)
        have continued := Script.History.next ran (.reduce (.bindPure returned (programContinuation first next invoke)))
        let wrap := fun finished => Script.pure (programReturn first next returned finished)
        exact ⟨.bind context wrap,
          continued.append io _ _ _ _ _ _ (history.bind io _ _ wrap _ _),
          (silent.bind wrap).trans (.single (.bindPure _ _))⟩


theorem machine_empty_silent {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
    (invoke : ∀ {γ}, Op γ → Script γ) (initial : σ) (value : α)
    (completed : source.Executes initial [] value) :
    Silent (.machine source invoke initial) (.pure ⟨value, [], completed⟩) := by
  generalize traceEq : ([] : List (Event Op)) = trace at completed
  induction completed with
  | @done state trace value completed =>
    subst trace
    have step := (program_empty_silent invoke _ _ completed).bind (machineContinuation source invoke state)
    exact .step (.machine source invoke state) (step.trans (.single (.bindPure _ _)))
  | @next state first next rest value stepped continued ih =>
    have lengths := List.append_eq_nil_iff.mp traceEq.symm
    obtain ⟨rfl, rfl⟩ := lengths
    have empty := ih rfl
    have step := (program_empty_silent invoke _ _ stepped).bind (machineContinuation source invoke state)
    refine .step (.machine source invoke state) (step.trans (.step (.bindPure _ _) ?_))
    exact (empty.bind _).trans (.single (.bindPure _ _))

/-- The source machine finishes after one selected call and any empty iterations. -/
inductive FinalCall {Op : Type → Type} {σ : Type} (source : Machine Op σ α) :
    σ → List (Event Op) → Op β → β → α → Prop where
  | done (invoked : Process.Effect.Invokes (source.step state) trace operation)
      (completed : Executes (source.step state) (trace ++ [⟨_, operation, result⟩]) (.inl value)) :
      FinalCall source state trace operation result value
  | nextEmpty (invoked : Process.Effect.Invokes (source.step state) trace operation)
      (stepped : Executes (source.step state) (trace ++ [⟨_, operation, result⟩]) (.inr next))
      (finished : source.Executes next [] value) :
      FinalCall source state trace operation result value
  | previous (stepped : Executes (source.step state) first (.inr next))
      (remaining : FinalCall source next rest operation result value) :
      FinalCall source state (first ++ rest) operation result value

theorem FinalCall.executed {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
    (initial : σ) (trace : List (Event Op)) (operation : Op β) (result : β) (value : α)
    (final : FinalCall source initial trace operation result value) :
    source.Executes initial (trace ++ [⟨β, operation, result⟩]) value := by
  induction final with
  | done invoked completed => exact .done completed
  | nextEmpty invoked stepped finished => simpa only [List.append_nil] using Machine.Executes.next stepped finished
  | previous stepped remaining ih =>
    simpa only [List.append_assoc] using Machine.Executes.next stepped ih

theorem machine_last_call_history (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) {Op : Type → Type} {σ : Type}
    (source : Machine Op σ α) (invoke : ∀ {γ}, Op γ → Script γ)
    (initial : σ) (trace : List (Event Op)) (operation : Op β) (result : β) (value : α)
    (final : FinalCall source initial trace operation result value)
    (before calledAt : world)
    (observed : Observes (fun before operation result after =>
      io.execute (invoke operation).interpret before result after) before trace calledAt) :
    ∃ context : Script.Context β {value : α // ∃ trace, source.Executes initial trace value},
      Script.History io (.machine source invoke initial) before (context.plug (invoke operation)) calledAt ∧
      Silent (context.plug (.pure result)) (.pure ⟨value, _, final.executed source initial trace operation result value⟩) := by
  induction final generalizing before calledAt with
  | @done state trace β operation value result invoked completed =>
    obtain ⟨context, history, silent⟩ :=
      program_last_call_history io runtime invoke (source.step state) trace operation invoked result (.inl value)
        completed before calledAt observed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    refine ⟨.bind context (machineContinuation source invoke state),
      expanded.append io _ _ _ _ _ _ (history.bind io _ _ (machineContinuation source invoke state) _ _), ?_⟩
    exact (silent.bind _).trans (.single (.bindPure _ _))
  | @nextEmpty state trace β operation next value result invoked stepped finished =>
    obtain ⟨context, history, silent⟩ :=
      program_last_call_history io runtime invoke (source.step state) trace operation invoked result (.inr next)
        stepped before calledAt observed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    refine ⟨.bind context (machineContinuation source invoke state),
      expanded.append io _ _ _ _ _ _ (history.bind io _ _ (machineContinuation source invoke state) _ _), ?_⟩
    exact (silent.bind _).trans (.step (.bindPure _ _)
      ((machine_empty_silent source invoke next value finished).bind _ |>.trans (.single (.bindPure _ _))))
  | @previous state first next rest β operation result value stepped remaining ih =>
    obtain ⟨middle, earlier, later⟩ := observed.split
    obtain ⟨context, history, silent⟩ := ih _ _ later
    let returned : {value // ∃ trace, Executes (source.step state) trace value} := ⟨.inr next, first, stepped⟩
    have stepHistory := program_execution_history io invoke
      (fun operation before after result executed => Script.interpret_history io runtime (invoke operation) before after result executed)
      (source.step state) first (.inr next) stepped _ _ earlier
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    have advanced := expanded.append io _ _ _ _ _ _
      (stepHistory.bind io _ _ (machineContinuation source invoke state) _ _)
    have continued := Script.History.next advanced (.reduce (.bindPure returned (machineContinuation source invoke state)))
    dsimp only [machineContinuation, returned] at continued
    let wrap := fun (following : {value // ∃ trace, source.Executes next trace value}) =>
      Script.pure (α := {value : α // ∃ trace, source.Executes state trace value}) ⟨following.val, by
        obtain ⟨tail, finished⟩ := following.property
        exact ⟨first ++ tail, Machine.Executes.next stepped finished⟩⟩
    exact ⟨.bind context wrap, continued.append io _ _ _ _ _ _ (history.bind io _ _ wrap _ _),
      (silent.bind wrap).trans (.single (.bindPure _ _))⟩


theorem write_final_call (descriptor : Fd) (bytes : ByteArray)
    (initial offset count : Nat) (trace : List (Event WriteEffects.Operation))
    (invoked : (WriteEffects.machine descriptor bytes).Invokes initial trace (.write descriptor bytes offset count))
    (written : USize) (finished : offset + written.toNat = bytes.size) :
    FinalCall (WriteEffects.machine descriptor bytes) initial trace (.write descriptor bytes offset count)
      (.ok written) (.ok ()) := by
  generalize operationEq : WriteEffects.Operation.write descriptor bytes offset count = operation at invoked
  induction invoked with
  | here invoked =>
    rw [← operationEq] at invoked
    rw [← operationEq]
    obtain ⟨rfl, _, _, rfl, rfl, unfinished⟩ :=
      Channel.write_step_invocation descriptor descriptor bytes bytes _ offset count _ invoked
    have nonzero : written ≠ 0 := by
      intro zero
      rw [zero] at finished
      simp only [USize.toNat_zero, Nat.add_zero] at finished
      omega
    have bounded : ¬ written.toNat > bytes.size - offset := by omega
    have advanced : Executes (WriteEffects.step descriptor bytes offset)
        [⟨SysResult USize, .write descriptor bytes offset (bytes.size - offset), .ok written⟩]
        (.inr (offset + written.toNat)) := by
      simp only [WriteEffects.step, show ¬ offset ≥ bytes.size by omega, ↓reduceIte]
      apply Executes.call
      simp only [beq_eq_false_iff_ne.mpr nonzero, Bool.false_eq_true, ↓reduceIte, bounded]
      exact .done
    refine .nextEmpty invoked advanced ?_
    apply Machine.Executes.done
    simp only [WriteEffects.machine, WriteEffects.step, finished, ge_iff_le, Nat.le_refl, ↓reduceIte]
    exact .done
  | next stepped remaining ih => exact .previous stepped (ih operationEq)


def FinalWrite : (operation : RawOperation α) → α → Prop
  | .read .., _ => False
  | .write .., .error _ => False
  | .write _ _ bytes offset _, .ok written => offset.toNat + written.toNat = bytes.size

theorem write_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (side : Side) (descriptor : Fd) (bytes : ByteArray) (fits : bytes.size ≤ USize.size)
    (operation : RawOperation β) (result : β) (finished : FinalWrite operation result)
    (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io (writeScript side descriptor bytes) operation before calledAt) :
    ∃ (residual : Script (SysResult Unit)) (resume : β → Script (SysResult Unit)),
      Script.History io (writeScript side descriptor bytes) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure (.ok ())) := by
  unfold writeScript at invoked ⊢
  split at invoked
  · exact False.elim invoked
  · rename_i valid
    rcases invoked.bind_cases io _ _ operation before calledAt with machine | ⟨value, middle, executed, next⟩
    · obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := machine
      cases actual with
      | write actual payload offset count =>
        obtain ⟨same, rfl⟩ := nested
        obtain ⟨rfl, rfl, _, within, _⟩ :=
          Channel.write_invocation_prefix descriptor actual bytes payload 0 offset count trace selected
        obtain ⟨types, values⟩ := Sigma.mk.inj same
        cases types
        cases eq_of_heq values
        cases result with
        | error error => exact False.elim finished
        | ok written =>
          have represented : (USize.ofNat offset).toNat = offset :=
            USize.toNat_ofNat_of_lt (by omega)
          have full : offset + written.toNat = payload.size := by
            simpa only [FinalWrite, represented] using finished
          have final := write_final_call actual payload 0 offset count trace selected written full
          obtain ⟨context, history, silent⟩ := machine_last_call_history io runtime
            (WriteEffects.machine actual payload) (writeOperation side) 0 trace
            (.write actual payload offset count) (.ok written) (.ok ()) final before _ earlier
          let project := fun (checked : {value // ∃ trace, (WriteEffects.machine actual payload).Executes 0 trace value}) =>
            Script.pure checked.val
          exact ⟨.bind (context.plug (writeOperation side (.write actual payload offset count))) project,
            fun returned => .bind (context.plug (.pure returned)) project,
            history.bind io _ _ project _ _,
            .bind ((Script.Awaits.native _).context context _ _ _),
            (silent.bind project).trans (.single (.bindPure _ _))⟩
    · exact False.elim next


theorem send_write_completes (descriptor actual : Fd) (response : Response) (bytes : ByteArray)
    (trace : List (Event SendEffects.Operation))
    (selected : Process.Effect.Invokes (SendEffects.program descriptor response) trace (.write actual bytes)) :
    Executes (SendEffects.program descriptor response)
      (trace ++ [⟨SysResult Unit, .write actual bytes, .ok ()⟩]) true := by
  unfold SendEffects.program at selected ⊢
  split at selected
  · cases selected
  · cases selected with
    | here => exact .call .done
    | step remaining => cases remaining

theorem send_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (descriptor : Fd) (response : Response) (operation : RawOperation β) (result : β)
    (finished : FinalWrite operation result) (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io (sendScript descriptor response) operation before calledAt) :
    ∃ (residual : Script (CustodyEffects.Checked (SendEffects.program descriptor response)))
      (resume : β → Script (CustodyEffects.Checked (SendEffects.program descriptor response)))
      (returned : CustodyEffects.Checked (SendEffects.program descriptor response)),
      Script.History io (sendScript descriptor response) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure returned) ∧ returned.val = true := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | write actual bytes =>
    obtain ⟨child, continueChild, childHistory, childAwait, childSilent⟩ :=
      write_cursor_finishes io runtime .server actual bytes
        (SendEffects.write_buffer_bounded descriptor actual response bytes trace selected) operation result finished enteredAt calledAt nested
    have completed := send_write_completes descriptor actual response bytes trace selected
    obtain ⟨context, history, silent⟩ := program_last_call_history io runtime sendOperation
      (SendEffects.program descriptor response) trace (.write actual bytes) selected (.ok ()) true
      completed before enteredAt earlier
    exact ⟨context.plug child, fun value => context.plug (continueChild value), ⟨true, _, completed⟩,
      history.append io _ _ _ _ _ _ (childHistory.context io context _ _ _ _),
      childAwait.context context _ _ _, (childSilent.context context).trans silent, rfl⟩


def ReturnsWith (selected : ∀ {β}, Op β → β → Prop) (post : α → Prop) : Program Op α → Prop
  | .done _ => True
  | .call operation next =>
      (∀ result, selected operation result → ∃ value, next result = .done value ∧ post value) ∧
      ∀ result, ReturnsWith selected post (next result)

theorem invocation_returns_with (selected : ∀ {β}, Op β → β → Prop) (post : α → Prop)
    (source : Program Op α) (returns : ReturnsWith selected post source)
    (trace : List (Event Op)) (operation : Op β) (invoked : Process.Effect.Invokes source trace operation)
    (result : β) (accepted : selected operation result) :
    ∃ value, Executes source (trace ++ [⟨β, operation, result⟩]) value ∧ post value := by
  induction invoked with
  | here =>
    obtain ⟨value, done, valid⟩ := returns.1 result accepted
    exact ⟨value, .call (done ▸ Executes.done), valid⟩
  | step previous ih =>
    obtain ⟨value, executed, valid⟩ := ih (returns.2 _) accepted
    exact ⟨value, .call executed, valid⟩

def CustodySent : (operation : CustodyEffects.Operation daemonPid α) → α → Prop
  | .send _ _, returned => returned.val = true
  | _, _ => False

def CustodyContinues (outcome : CustodyEffects.Outcome daemonPid) : Prop :=
  ∃ inventory, outcome = .continue inventory

private theorem respond_continues (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response : Response) : ReturnsWith CustodySent CustodyContinues (CustodyEffects.respond descriptor inventory response) := by
  refine ⟨?_, fun _ => trivial⟩
  intro returned accepted
  exact ⟨.continue inventory, by simp only [CustodySent] at accepted; simp only [accepted, ↓reduceIte], inventory, rfl⟩

theorem custody_sent_continues (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    ReturnsWith CustodySent CustodyContinues (CustodyEffects.program descriptor inventory request) := by
  cases request with
  | ping => trivial
  | register group =>
    refine ⟨(by intro result impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> exact respond_continues _ _ _
  | confirm token =>
    simp only [CustodyEffects.program]
    split <;> exact respond_continues _ _ _
  | abort token =>
    refine ⟨(by intro result impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact respond_continues _ _ _
  | signal token kind =>
    refine ⟨(by intro result impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val with
    | error error => exact respond_continues _ _ _
    | ok value => cases value; exact respond_continues _ _ _
  | release token =>
    refine ⟨(by intro result impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact respond_continues _ _ _

theorem custody_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (operation : RawOperation β) (result : β) (finished : FinalWrite operation result)
    (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io (custodyScript descriptor inventory request) operation before calledAt) :
    ∃ (residual : Script (CustodyEffects.Checked (CustodyEffects.program descriptor inventory request)))
      (resume : β → Script (CustodyEffects.Checked (CustodyEffects.program descriptor inventory request)))
      (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request)),
      Script.History io (custodyScript descriptor inventory request) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure returned) ∧ CustodyContinues returned.val := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | register inventory group =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.register inventory group))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ nested)
  | abort inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.abort inventory token))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ nested)
  | signal inventory token kind =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.signal inventory token kind))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ nested)
  | release inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.release inventory token))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ nested)
  | send actual response =>
    obtain ⟨child, continueChild, sent, childHistory, childAwait, childSilent, accepted⟩ :=
      send_cursor_finishes io runtime actual response operation result finished enteredAt calledAt nested
    obtain ⟨value, completed, continues⟩ := invocation_returns_with CustodySent CustodyContinues
      (CustodyEffects.program descriptor inventory request) (custody_sent_continues descriptor inventory request)
      trace (.send actual response) selected sent accepted
    obtain ⟨context, history, silent⟩ := program_last_call_history io runtime custodyOperation
      (CustodyEffects.program descriptor inventory request) trace (.send actual response) selected sent value
      completed before enteredAt earlier
    exact ⟨context.plug child, fun value => context.plug (continueChild value), ⟨value, _, completed⟩,
      history.append io _ _ _ _ _ _ (childHistory.context io context _ _ _ _),
      childAwait.context context _ _ _, (childSilent.context context).trans silent, continues⟩


def ControlReturned : (operation : ControlEffects.Operation daemonPid α) → α → Prop
  | .send _ _, returned => returned.val = true
  | .custody _ _ _, returned => CustodyContinues returned.val
  | .clock, _ => False

def ControlContinues (outcome : ControlEffects.Outcome daemonPid) : Prop :=
  ∃ state, outcome = .continue state

private theorem control_respond_continues (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (response : Response) :
    ReturnsWith ControlReturned ControlContinues (ControlEffects.respond descriptor state response) := by
  refine ⟨?_, fun _ => trivial⟩
  intro returned accepted
  exact ⟨.continue state, by simp only [ControlReturned] at accepted; simp only [accepted, ↓reduceIte], state, rfl⟩

private theorem control_request_continues (descriptor : Fd) (state : ControlEffects.State daemonPid) (request : Request) :
    ReturnsWith ControlReturned ControlContinues (ControlEffects.request descriptor state request) := by
  cases request with
  | ping =>
    refine ⟨(by intro observed impossible; cases impossible), ?_⟩
    intro observed
    cases observed with
    | error error => trivial
    | ok now =>
      dsimp only [ControlEffects.request]
      split
      · trivial
      · rename_i heartbeat renewed
        refine ⟨?_, fun _ => trivial⟩
        intro returned accepted
        refine ⟨.continue { state with heartbeat }, ?_, { state with heartbeat }, rfl⟩
        simp only [ControlReturned] at accepted
        simp only [accepted, ↓reduceIte]
  | register | confirm | abort | signal | release =>
    refine ⟨?_, fun _ => trivial⟩
    intro returned accepted
    obtain ⟨inventory, same⟩ := accepted
    refine ⟨.continue { state with registrations := inventory }, ?_, _, rfl⟩
    simp only [same]

theorem control_returned_continues (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    ReturnsWith ControlReturned ControlContinues (ControlEffects.frame descriptor state bytes) := by
  unfold ControlEffects.frame
  split
  · exact control_respond_continues _ _ _
  · exact control_request_continues _ _ _

theorem control_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (operation : RawOperation β) (result : β) (finished : FinalWrite operation result)
    (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io (controlScript descriptor state bytes) operation before calledAt) :
    ∃ (residual : Script (CustodyEffects.Checked (ControlEffects.frame descriptor state bytes)))
      (resume : β → Script (CustodyEffects.Checked (ControlEffects.frame descriptor state bytes)))
      (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes)),
      Script.History io (controlScript descriptor state bytes) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure returned) ∧ ControlContinues returned.val := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  have childResult : ∃ (child : Script γ) (continueChild : β → Script γ) (returned : γ),
      Script.History io (controlOperation actual) enteredAt child calledAt ∧
      Script.Awaits child operation continueChild ∧ Silent (continueChild result) (.pure returned) ∧
      ControlReturned actual returned := by
    cases actual with
    | clock => exact False.elim (SessionOrigins.NoRaw.excludes io clockScript SessionOrigins.clock_no_raw _ _ _ nested)
    | send actual response => exact send_cursor_finishes io runtime actual response operation result finished _ _ nested
    | custody actual inventory request =>
      exact custody_cursor_finishes io runtime actual inventory request operation result finished _ _ nested
  obtain ⟨child, continueChild, returned, childHistory, childAwait, childSilent, accepted⟩ := childResult
  obtain ⟨value, completed, continues⟩ := invocation_returns_with ControlReturned ControlContinues
    (ControlEffects.frame descriptor state bytes) (control_returned_continues descriptor state bytes)
    trace actual selected returned accepted
  obtain ⟨context, history, silent⟩ := program_last_call_history io runtime controlOperation
    (ControlEffects.frame descriptor state bytes) trace actual selected returned value completed before enteredAt earlier
  exact ⟨context.plug child, fun value => context.plug (continueChild value), ⟨value, _, completed⟩,
    history.append io _ _ _ _ _ _ (childHistory.context io context _ _ _ _),
    childAwait.context context _ _ _, (childSilent.context context).trans silent, continues⟩


theorem frames_end_no_invocation (descriptor : Fd) (frames : Array ByteArray)
    (index : Nat) (state : ControlEffects.State daemonPid) (ended : frames[index]? = none)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (operation : ControlEffects.Frames.Operation daemonPid α) :
    ¬ (ControlEffects.Frames.machine descriptor frames).Invokes (index, state) trace operation := by
  intro invoked
  cases invoked with
  | here invoked =>
    simp only [ControlEffects.Frames.machine, ended] at invoked
    cases invoked
  | next stepped remaining =>
    simp only [ControlEffects.Frames.machine, ended] at stepped
    cases stepped

def SingleFrame (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    ControlEffects.Frames.Operation daemonPid α → Prop
  | .dispatch actual current selected => actual = descriptor ∧ current = state ∧ selected = bytes

theorem single_frame_invocation (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (operation : ControlEffects.Frames.Operation daemonPid α)
    (invoked : (ControlEffects.Frames.machine descriptor #[bytes]).Invokes (0, state) trace operation) :
    trace = [] ∧ SingleFrame descriptor state bytes operation := by
  cases invoked with
  | here invoked =>
    simp only [ControlEffects.Frames.machine, Array.getElem?_singleton, ↓reduceIte] at invoked
    cases invoked with
    | here => exact ⟨rfl, rfl, rfl, rfl⟩
    | step remaining =>
      dsimp only at remaining
      split at remaining <;> cases remaining
  | next stepped remaining =>
    simp only [ControlEffects.Frames.machine, Array.getElem?_singleton, ↓reduceIte] at stepped
    cases stepped with
    | call stepped =>
      dsimp only at stepped
      split at stepped
      · cases stepped
      · cases stepped
        exact False.elim (frames_end_no_invocation descriptor #[bytes] 1 _ (by simp)
          _ _ remaining)

theorem single_frame_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (operation : RawOperation β) (result : β) (finished : FinalWrite operation result)
    (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io (framesScript descriptor state #[bytes] 0) operation before calledAt) :
    ∃ (residual : Script {value // ∃ trace, (ControlEffects.Frames.machine descriptor #[bytes]).Executes (0, state) trace value})
      (resume : β → Script {value // ∃ trace, (ControlEffects.Frames.machine descriptor #[bytes]).Executes (0, state) trace value})
      (returned : {value // ∃ trace, (ControlEffects.Frames.machine descriptor #[bytes]).Executes (0, state) trace value}),
      Script.History io (framesScript descriptor state #[bytes] 0) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure returned) ∧ ControlContinues returned.val := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | dispatch actual current payload =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := single_frame_invocation descriptor state bytes trace
      (.dispatch actual current payload) selected
    cases earlier
    obtain ⟨child, continueChild, returned, childHistory, childAwait, childSilent, next, same⟩ :=
      control_cursor_finishes io runtime actual current payload operation result finished before calledAt nested
    have advanced : Executes ((ControlEffects.Frames.machine actual #[payload]).step (0, current))
        [⟨_, .dispatch actual current payload, returned⟩] (.inr (1, next)) := by
      simp only [ControlEffects.Frames.machine, Array.getElem?_singleton, ↓reduceIte]
      exact .call (by simp only [same]; exact .done)
    have final : FinalCall (ControlEffects.Frames.machine actual #[payload]) (0, current) []
        (.dispatch actual current payload) returned (.continue next) := by
      refine .nextEmpty ?_ advanced ?_
      · simp only [ControlEffects.Frames.machine, Array.getElem?_singleton, ↓reduceIte]
        exact .here
      · apply Machine.Executes.done
        simp only [ControlEffects.Frames.machine, Array.getElem?_singleton, Nat.one_ne_zero, ↓reduceIte]
        exact .done
    obtain ⟨context, history, silent⟩ := machine_last_call_history io runtime
      (ControlEffects.Frames.machine actual #[payload]) framesOperation (0, current) []
      (.dispatch actual current payload) returned (.continue next) final before before .nil
    exact ⟨context.plug child, fun value => context.plug (continueChild value), ⟨_, _, final.executed ..⟩,
      history.append io _ _ _ _ _ _ (childHistory.context io context _ _ _ _),
      childAwait.context context _ _ _, (childSilent.context context).trans silent, next, rfl⟩


theorem receive_frames_cursor_finishes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid) (chunk frame : ByteArray)
    (space : controlBufferSize - state.framer.pendingSize ≠ 0) (nonempty : chunk.isEmpty = false)
    (single : (state.framer.feed chunk).frames = #[frame])
    (valid : (state.framer.feed chunk).error = none)
    (empty : (state.framer.feed chunk).framer = Framer.empty)
    (operation : RawOperation β) (result : β) (finished : FinalWrite operation result)
    (before framesAt calledAt : world)
    (received : io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
      before (.ok chunk) framesAt)
    (nested : SessionOrigins.RawInvokes io (framesScript descriptor state.control #[frame] 0)
      operation framesAt calledAt) :
    ∃ (residual : Script (CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)))
      (resume : β → Script (CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)))
      (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state))
      (next : ControlEffects.Receive.State daemonPid),
      Script.History io (receiveScript descriptor state) before residual calledAt ∧
      Script.Awaits residual operation resume ∧ Silent (resume result) (.pure returned) ∧
      returned.val = .consumed next ∧ next.framer = Framer.empty := by
  obtain ⟨child, continueChild, returned, childHistory, childAwait, childSilent, next, same⟩ :=
    single_frame_cursor_finishes io runtime descriptor state.control frame operation result finished framesAt calledAt nested
  let read : ControlEffects.Receive.Operation daemonPid (SysResult ByteArray) :=
    .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize))
  let trace : List (Event (ControlEffects.Receive.Operation daemonPid)) := [⟨SysResult ByteArray, read, .ok chunk⟩]
  let dispatch : ControlEffects.Receive.Operation daemonPid _ := .frames descriptor state.control #[frame]
  have selected : Process.Effect.Invokes (ControlEffects.Receive.program descriptor state) trace dispatch := by
    simp only [ControlEffects.Receive.program, beq_eq_false_iff_ne.mpr space, Bool.false_eq_true, ↓reduceIte]
    apply Process.Effect.Invokes.step
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
    rw [single]
    exact .here
  have completed : Executes (ControlEffects.Receive.program descriptor state)
      (trace ++ [⟨_, dispatch, returned⟩]) (.consumed ⟨next, Framer.empty⟩) := by
    simp only [ControlEffects.Receive.program, beq_eq_false_iff_ne.mpr space, Bool.false_eq_true, ↓reduceIte]
    apply Executes.call
    simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
    rw [single]
    apply Executes.call
    simp only [same, valid, empty]
    exact .done
  have observed : Observes (fun before operation result after =>
      io.execute (receiveOperation operation).interpret before result after) before trace framesAt := by
    exact .cons (by simpa only [read, receive_operation_source, ControlEffects.Receive.invoke] using received) .nil
  obtain ⟨context, history, silent⟩ := program_last_call_history io runtime receiveOperation
    (ControlEffects.Receive.program descriptor state) trace dispatch selected returned (.consumed ⟨next, Framer.empty⟩)
    completed before framesAt observed
  exact ⟨context.plug child, fun value => context.plug (continueChild value), ⟨_, _, completed⟩, ⟨next, Framer.empty⟩,
    history.append io _ _ _ _ _ _ (childHistory.context io context _ _ _ _),
    childAwait.context context _ _ _, (childSilent.context context).trans silent, rfl, rfl⟩

end Process.SessionResidual
