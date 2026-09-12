module

public import Process.SessionDuplex
import all Process.SessionDuplex
import all ProcessGuard.Posix
import all Process.Guard.Client
import all ProcessGuard.Replies
import all ProcessGuard.ControlEffects
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects

public section

namespace Process.SessionScript

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client
open Process.SessionDuplex

/-- Nested source interpreters with their original checked result types. -/
inductive Script : Type → Type 1 where
  | pure (value : α) : Script α
  | bind (action : Script α) (next : α → Script β) : Script β
  | native (operation : RawOperation α) : Script α
  | auxiliary (action : IO α) : Script α
  | program {Op : Type → Type} (source : Program Op α) (invoke : ∀ {β}, Op β → Script β) :
      Script {value : α // ∃ trace, Executes source trace value}
  | machine {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
      (invoke : ∀ {β}, Op β → Script β) (initial : σ) :
      Script {value : α // ∃ trace, source.Executes initial trace value}

def Script.interpret : Script α → IO α
  | .pure value => Pure.pure value
  | .bind action next => action.interpret >>= fun value => (next value).interpret
  | .native operation => operation.invoke
  | .auxiliary action => action
  | .program source invoke => source.interpret fun operation => (invoke operation).interpret
  | .machine source invoke initial => source.interpret (fun operation => (invoke operation).interpret) initial

/-- Dynamic call context retains actual earlier source executions. The target
is an IO leaf, not an assumed result of the enclosing source action. -/
inductive Script.Invokes (io : MonadSemantics IO world) :
    Script α → IO β → world → world → Prop where
  | native (operation : RawOperation α) : Invokes io (.native operation) operation.invoke state state
  | auxiliary (action : IO α) : Invokes io (.auxiliary action) action state state
  | bindAction : Invokes io action target before calledAt →
      Invokes io (.bind action next) target before calledAt
  | bindNext : io.execute action.interpret before value middle →
      Invokes io (next value) target middle calledAt →
      Invokes io (.bind action next) target before calledAt
  | program {Op : Type → Type} (source : Program Op α) (invoke : ∀ {γ}, Op γ → Script γ)
      (operation : Op γ) (trace : List (Event Op))
      (selected : Process.Effect.Invokes source trace operation)
      (earlier : Observes (fun before operation returned after =>
        io.execute (invoke operation).interpret before returned after) before trace enteredAt)
      (nested : Invokes io (invoke operation) target enteredAt calledAt) :
      Invokes io (.program source invoke) target before calledAt
  | machine {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
      (invoke : ∀ {γ}, Op γ → Script γ) (initial : σ)
      (operation : Op γ) (trace : List (Event Op))
      (selected : source.Invokes initial trace operation)
      (earlier : Observes (fun before operation returned after =>
        io.execute (invoke operation).interpret before returned after) before trace enteredAt)
      (nested : Invokes io (invoke operation) target enteredAt calledAt) :
      Invokes io (.machine source invoke initial) target before calledAt

theorem Script.Invokes.bind_cases (io : MonadSemantics IO world)
    (action : Script α) (next : α → Script β) (target : IO γ) (before calledAt : world)
    (invoked : Invokes io (.bind action next) target before calledAt) :
    Invokes io action target before calledAt ∨
      ∃ value middle, io.execute action.interpret before value middle ∧
        Invokes io (next value) target middle calledAt := by
  cases invoked with
  | bindAction invoked => exact .inl invoked
  | bindNext executed invoked => exact .inr ⟨_, _, executed, invoked⟩

/-- Runtime call-stack provenance for source interpreter leaves. It identifies
the original source action and call site without imposing an output property. -/
structure CallTreeBoundary (io : MonadSemantics IO world) where
  called : {α β : Type} → IO α → Nat → world → IO β → Nat → world → Prop
  source : ∀ {α β : Type} (script : Script α) (rootToken childToken : Nat)
      (target : IO β) (before calledAt : world),
    called script.interpret rootToken before target childToken calledAt →
    Script.Invokes io script target before calledAt

def programReturn {Op : Type → Type} (operation : Op β) (next : β → Program Op α) (result : β)
    (returned : {value : α // ∃ trace, Executes (next result) trace value}) :
    {value : α // ∃ trace, Executes (.call operation next) trace value} :=
  ⟨returned.val, by
    obtain ⟨trace, executed⟩ := returned.property
    exact ⟨⟨_, operation, result⟩ :: trace, .call executed⟩⟩

def programContinuation {Op : Type → Type} (operation : Op β) (next : β → Program Op α)
    (invoke : ∀ {γ}, Op γ → Script γ) (result : β) :
    Script {value : α // ∃ trace, Executes (.call operation next) trace value} :=
  .bind (.program (next result) invoke) fun returned => .pure (programReturn operation next result returned)

def machineContinuation {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
    (invoke : ∀ {γ}, Op γ → Script γ) (initial : σ)
    (returned : {value // ∃ trace, Executes (source.step initial) trace value}) :
    Script {value : α // ∃ trace, source.Executes initial trace value} :=
  match eq : returned.val with
  | .inl value => .pure ⟨value, by
      obtain ⟨trace, executed⟩ := returned.property
      exact ⟨trace, .done (eq ▸ executed)⟩⟩
  | .inr next => .bind (.machine source invoke next) fun following => .pure ⟨following.val, by
      obtain ⟨first, executed⟩ := returned.property
      obtain ⟨rest, continued⟩ := following.property
      exact ⟨first ++ rest, .next (eq ▸ executed) continued⟩⟩

/-- Administrative steps unfold only the original source interpreter nodes. -/
inductive Script.Reduce : Script α → Script α → Prop where
  | bindPure (value : α) (next : α → Script β) : Reduce (.bind (.pure value) next) (next value)
  | bindAction : Reduce action continued → Reduce (.bind action next) (.bind continued next)
  | programDone {Op : Type → Type} (value : α) (invoke : ∀ {γ}, Op γ → Script γ) :
      Reduce (.program (Program.done value) invoke) (.pure ⟨value, ⟨[], .done⟩⟩)
  | programCall {Op : Type → Type} (operation : Op β) (next : β → Program Op α)
      (invoke : ∀ {γ}, Op γ → Script γ) :
      Reduce (.program (.call operation next) invoke) (.bind (invoke operation) (programContinuation operation next invoke))
  | machine {Op : Type → Type} {σ : Type} (source : Machine Op σ α)
      (invoke : ∀ {γ}, Op γ → Script γ) (initial : σ) :
      Reduce (.machine source invoke initial)
        (.bind (.program (source.step initial) invoke) (machineContinuation source invoke initial))

/-- The next native call is reached through the current, single continuation stack. -/
inductive Script.Awaits : Script α → RawOperation β → (β → Script α) → Prop where
  | native (operation : RawOperation α) : Awaits (.native operation) operation Script.pure
  | bind : Awaits action operation resume →
      Awaits (.bind action next) operation (fun value => .bind (resume value) next)

inductive Script.Auxiliary : Script α → IO β → (β → Script α) → Prop where
  | auxiliary (action : IO α) : Auxiliary (.auxiliary action) action Script.pure
  | bind : Auxiliary action operation resume →
      Auxiliary (.bind action next) operation (fun value => .bind (resume value) next)

inductive Script.Step (io : MonadSemantics IO world) :
    Script α → world → Script α → world → Prop where
  | reduce : Reduce before after → Step io before state after state
  | native (operation : RawOperation β) (resume : β → Script α)
      (selected : Awaits source operation resume)
      (executed : io.execute operation.invoke before result after) : Step io source before (resume result) after
  | auxiliary (operation : IO β) (resume : β → Script α)
      (selected : Auxiliary source operation resume)
      (executed : io.execute operation before result after) : Step io source before (resume result) after

inductive Script.History (io : MonadSemantics IO world) :
    Script α → world → Script α → world → Prop where
  | initial : History io script state script state
  | next : History io initial first before middle → Step io before middle after last →
      History io initial first after last

theorem Script.History.append (io : MonadSemantics IO world)
    (initial middle final : Script α) (before between after : world)
    (first : History io initial before middle between) (rest : History io middle between final after) :
    History io initial before final after := by
  induction rest with
  | initial => exact first
  | next previous step ih => exact .next ih step

theorem Script.History.bind (io : MonadSemantics IO world) (initial final : Script α)
    (next : α → Script β) (before after : world)
    (history : History io initial before final after) :
    History io (.bind initial next) before (.bind final next) after := by
  induction history with
  | initial => exact .initial
  | next previous step ih =>
    apply History.next ih
    cases step with
    | reduce reduced => exact .reduce (.bindAction reduced)
    | native operation resume selected executed => exact .native operation _ (.bind selected) executed
    | auxiliary operation resume selected executed => exact .auxiliary operation _ (.bind selected) executed

private theorem program_execution_history (io : MonadSemantics IO world)
    {Op : Type → Type} (invoke : ∀ {β}, Op β → Script β)
    (operations : ∀ {β} (operation : Op β) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (source : Program Op α) (trace : List (Event Op)) (result : α)
    (executed : Executes source trace result) (before after : world)
    (observed : Observes (fun before operation result after =>
      io.execute (invoke operation).interpret before result after) before trace after) :
    Script.History io (.program source invoke) before (.pure ⟨result, ⟨trace, executed⟩⟩) after := by
  induction executed generalizing before after with
  | done =>
    cases observed
    exact .next .initial (.reduce (.programDone _ invoke))
  | @call β next tail result operation value executed ih =>
    cases observed with
    | cons called observed =>
      have operationHistory := operations operation _ _ value called
      have following := ih _ _ observed
      have began : Script.History io (.program (.call operation next) invoke) before
          (.bind (invoke operation) (programContinuation operation next invoke)) before :=
        .next .initial (.reduce (.programCall operation next invoke))
      have invoked := began.append io _ _ _ _ _ _
        (operationHistory.bind io _ _ (programContinuation operation next invoke) _ _)
      have continued := Script.History.next invoked (.reduce (.bindPure value (programContinuation operation next invoke)))
      have wrapped := following.bind io _ _ (fun returned =>
        Script.pure (α := {value : α // ∃ trace, Executes (.call operation next) trace value}) ⟨returned.val, by
        obtain ⟨trace, finished⟩ := returned.property
        exact ⟨⟨_, operation, value⟩ :: trace, Executes.call finished⟩⟩) _ _
      exact .next (continued.append io _ _ _ _ _ _ wrapped) (.reduce (.bindPure _ _))

private theorem program_interpret_history (io : MonadSemantics IO world)
    {Op : Type → Type} (source : Program Op α) (invoke : ∀ {β}, Op β → Script β)
    (operations : ∀ {β} (operation : Op β) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (before after : world) (returned : {result // ∃ trace, Executes source trace result})
    (execution : io.execute (source.interpret fun operation => (invoke operation).interpret) before returned after) :
    Script.History io (.program source invoke) before (.pure returned) after := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (invoke operation).interpret before result after)
    (fun operation => (invoke operation).interpret) (fun value => value) source before after returned execution
  exact program_execution_history io invoke operations source trace returned.val executed before after observed

private theorem machine_execution_history (io : MonadSemantics IO world)
    {Op : Type → Type} {σ : Type} (source : Machine Op σ α) (invoke : ∀ {β}, Op β → Script β)
    (operations : ∀ {β} (operation : Op β) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (initial : σ) (before after : world) (result : α)
    (execution : Machine.Evaluates io source (fun operation => (invoke operation).interpret) initial before result after) :
    ∃ returned : {value // ∃ trace, source.Executes initial trace value}, returned.val = result ∧
      Script.History io (.machine source invoke initial) before (.pure returned) after := by
  induction execution with
  | @done state before after value returned executed resultEq =>
    rcases returned with ⟨observed, certificate⟩
    cases resultEq
    let returned : {value // ∃ trace, Executes (source.step state) trace value} := ⟨.inl value, certificate⟩
    have stepHistory := program_interpret_history io (source.step state) invoke operations _ _ returned executed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    have stepped := expanded.append io _ _ _ _ _ _ (stepHistory.bind io _ _ (machineContinuation source invoke state) _ _)
    have finished := Script.History.next stepped (.reduce (.bindPure returned (machineContinuation source invoke state)))
    dsimp only [machineContinuation, returned] at finished
    exact ⟨_, rfl, finished⟩
  | @next state before middle next result after returned executed resultEq rest ih =>
    rcases returned with ⟨observed, certificate⟩
    cases resultEq
    let returned : {value // ∃ trace, Executes (source.step state) trace value} := ⟨.inr next, certificate⟩
    have resultEq : returned.val = .inr next := rfl
    obtain ⟨following, same, history⟩ := ih
    have stepHistory := program_interpret_history io (source.step state) invoke operations _ _ returned executed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    have stepped := expanded.append io _ _ _ _ _ _ (stepHistory.bind io _ _ (machineContinuation source invoke state) _ _)
    have continued := Script.History.next stepped (.reduce (.bindPure returned (machineContinuation source invoke state)))
    dsimp only [machineContinuation, returned] at continued
    let wrap := fun (following : {value // ∃ trace, source.Executes next trace value}) =>
      Script.pure (α := {value : α // ∃ trace, source.Executes state trace value}) ⟨following.val, by
      obtain ⟨first, executed⟩ := returned.property
      obtain ⟨rest, finished⟩ := following.property
      exact ⟨first ++ rest, Machine.Executes.next (resultEq ▸ executed) finished⟩⟩
    have completed := continued.append io _ _ _ _ _ _ (history.bind io _ _ wrap _ _)
    exact ⟨_, same, .next completed (.reduce (.bindPure following wrap))⟩

/-- Actual IO execution unfolds into one consistent source-continuation history. -/
theorem Script.interpret_history (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (script : Script α) (before after : world) (returned : α)
    (execution : io.execute script.interpret before returned after) :
    History io script before (.pure returned) after := by
  induction script generalizing before after with
  | pure value =>
    obtain ⟨same, unchanged⟩ := io.pure_inv execution
    subst returned; subst after
    exact .initial
  | bind action next ihAction ihNext =>
    obtain ⟨middle, value, executed, continued⟩ := io.bind_inv execution
    have left := (ihAction _ _ _ executed).bind io _ _ next _ _
    have started := History.next left (.reduce (.bindPure value next))
    exact started.append io _ _ _ _ _ _ (ihNext value _ _ _ continued)
  | native operation => exact .next .initial (.native operation Script.pure (.native operation) execution)
  | auxiliary action => exact .next .initial (.auxiliary action Script.pure (.auxiliary action) execution)
  | program source invoke ih => exact program_interpret_history io source invoke ih before after returned execution
  | machine source invoke initial ih =>
    obtain ⟨checked, same, history⟩ := machine_execution_history io source invoke ih initial before after returned.val
      (runtime.unfolds source (fun operation => (invoke operation).interpret) initial before after returned execution)
    have equal : checked = returned := Subtype.ext same
    exact equal ▸ history

inductive Script.Context : Type → Type → Type 1 where
  | hole : Context α α
  | bind (inner : Context α β) (next : β → Script γ) : Context α γ

def Script.Context.plug : Context α β → Script α → Script β
  | .hole, script => script
  | .bind inner next, script => .bind (inner.plug script) next

theorem Script.History.context (io : MonadSemantics IO world) (context : Context α β)
    (initial final : Script α) (before after : world) (history : History io initial before final after) :
    History io (context.plug initial) before (context.plug final) after := by
  induction context with
  | hole => exact history
  | bind inner next ih => exact ih.bind io _ _ next _ _

theorem Script.Awaits.context (context : Context α β) (script : Script α) (operation : RawOperation γ)
    (resume : γ → Script α) (selected : Awaits script operation resume) :
    Awaits (context.plug script) operation (fun value => context.plug (resume value)) := by
  induction context with
  | hole => exact selected
  | bind inner next ih => exact .bind ih

theorem Script.Auxiliary.context (context : Context α β) (script : Script α) (operation : IO γ)
    (resume : γ → Script α) (selected : Auxiliary script operation resume) :
    Auxiliary (context.plug script) operation (fun value => context.plug (resume value)) := by
  induction context with
  | hole => exact selected
  | bind inner next ih => exact .bind ih

inductive Script.Prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io) :
    Script α → world → world → Prop where
  | stopped : History io initial before residual after → Prefix io partialIO initial before after
  | native (operation : RawOperation β) (resume : β → Script α)
      (earlier : History io initial before residual calledAt)
      (selected : Awaits residual operation resume)
      (active : partialIO.progress operation.invoke calledAt after) : Prefix io partialIO initial before after
  | auxiliary (operation : IO β) (resume : β → Script α)
      (earlier : History io initial before residual calledAt)
      (selected : Auxiliary residual operation resume)
      (active : partialIO.progress operation calledAt after) : Prefix io partialIO initial before after

theorem Script.Prefix.context (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (context : Context α β) (script : Script α) (before after : world)
    (progressed : Prefix io partialIO script before after) :
    Prefix io partialIO (context.plug script) before after := by
  cases progressed with
  | stopped history => exact .stopped (history.context io context _ _ _ _)
  | native operation resume history selected active =>
    exact .native operation _ (history.context io context _ _ _ _) (selected.context context _ _ _) active
  | auxiliary operation resume history selected active =>
    exact .auxiliary operation _ (history.context io context _ _ _ _) (selected.context context _ _ _) active

theorem Script.Prefix.prepend (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (initial middle : Script α) (before between after : world)
    (earlier : History io initial before middle between) (progressed : Prefix io partialIO middle between after) :
    Prefix io partialIO initial before after := by
  cases progressed with
  | stopped history => exact .stopped (earlier.append io _ _ _ _ _ _ history)
  | native operation resume history selected active =>
    exact .native operation resume (earlier.append io _ _ _ _ _ _ history) selected active
  | auxiliary operation resume history selected active =>
    exact .auxiliary operation resume (earlier.append io _ _ _ _ _ _ history) selected active

theorem program_invocation_history (io : MonadSemantics IO world)
    {Op : Type → Type} (invoke : ∀ {γ}, Op γ → Script γ)
    (operations : ∀ {γ} (operation : Op γ) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (source : Program Op α) (trace : List (Event Op)) (operation : Op β)
    (invoked : Process.Effect.Invokes source trace operation) (before calledAt : world)
    (observed : Observes (fun before operation result after =>
      io.execute (invoke operation).interpret before result after) before trace calledAt) :
    ∃ context : Script.Context β {value : α // ∃ trace, Executes source trace value},
      Script.History io (.program source invoke) before (context.plug (invoke operation)) calledAt := by
  induction invoked generalizing before calledAt with
  | here =>
    cases observed
    exact ⟨.bind .hole (programContinuation _ _ invoke), .next .initial (.reduce (.programCall _ _ invoke))⟩
  | @step γ next tail operation first result invoked ih =>
    cases observed with
    | cons executed observed =>
      obtain ⟨context, history⟩ := ih _ _ observed
      have prior := operations first _ _ result executed
      have expanded : Script.History io (.program (.call first next) invoke) before
          (.bind (invoke first) (programContinuation first next invoke)) before :=
        .next .initial (.reduce (.programCall first next invoke))
      have ran := expanded.append io _ _ _ _ _ _ (prior.bind io _ _ (programContinuation first next invoke) _ _)
      have continued := Script.History.next ran (.reduce (.bindPure result (programContinuation first next invoke)))
      let wrap := fun returned => Script.pure (programReturn first next result returned)
      exact ⟨.bind context wrap, continued.append io _ _ _ _ _ _ (history.bind io _ _ wrap _ _)⟩

private theorem program_interpret_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) {Op : Type → Type}
    (source : Program Op α) (invoke : ∀ {β}, Op β → Script β)
    (operations : ∀ {β} (operation : Op β) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (prefixes : ∀ {β} (operation : Op β) before after,
      partialIO.progress (invoke operation).interpret before after →
      Script.Prefix io partialIO (invoke operation) before after)
    (before after : world)
    (progressed : partialIO.progress (source.interpret fun operation => (invoke operation).interpret) before after) :
    Script.Prefix io partialIO (.program source invoke) before after := by
  cases Program.interpret_prefix io partialIO (fun operation => (invoke operation).interpret)
      source before after progressed with
  | completed trace result followed observed =>
    exact .stopped (program_execution_history io invoke operations source trace result followed before after observed)
  | invoking trace operation calledAt followed observed active =>
    obtain ⟨context, history⟩ := program_invocation_history io invoke operations source trace operation followed
      before calledAt observed
    exact (prefixes operation calledAt after active).context io partialIO context _ _ _ |>.prepend
      io partialIO _ _ _ _ _ history

theorem machine_invocation_history (io : MonadSemantics IO world)
    {Op : Type → Type} {σ : Type} (source : Machine Op σ α) (invoke : ∀ {γ}, Op γ → Script γ)
    (operations : ∀ {γ} (operation : Op γ) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (initial : σ) (trace : List (Event Op)) (operation : Op β)
    (invoked : source.Invokes initial trace operation) (before calledAt : world)
    (observed : Observes (fun before operation result after =>
      io.execute (invoke operation).interpret before result after) before trace calledAt) :
    ∃ context : Script.Context β {value : α // ∃ trace, source.Executes initial trace value},
      Script.History io (.machine source invoke initial) before (context.plug (invoke operation)) calledAt := by
  induction invoked generalizing before calledAt with
  | @here state trace operation selected =>
    obtain ⟨context, history⟩ := program_invocation_history io invoke operations (source.step state) trace operation
      selected before calledAt observed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    exact ⟨.bind context (machineContinuation source invoke state),
      expanded.append io _ _ _ _ _ _ (history.bind io _ _ (machineContinuation source invoke state) _ _)⟩
  | @next state first next rest operation executed invoked ih =>
    obtain ⟨middle, earlier, later⟩ := observed.split
    obtain ⟨context, history⟩ := ih _ _ later
    let returned : {value // ∃ trace, Executes (source.step state) trace value} := ⟨.inr next, first, executed⟩
    have stepHistory := program_execution_history io invoke operations (source.step state) first (.inr next)
      executed _ _ earlier
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    have stepped := expanded.append io _ _ _ _ _ _ (stepHistory.bind io _ _ (machineContinuation source invoke state) _ _)
    have continued := Script.History.next stepped (.reduce (.bindPure returned (machineContinuation source invoke state)))
    dsimp only [machineContinuation, returned] at continued
    let wrap := fun (following : {value // ∃ trace, source.Executes next trace value}) =>
      Script.pure (α := {value : α // ∃ trace, source.Executes state trace value}) ⟨following.val, by
        obtain ⟨tail, finished⟩ := following.property
        exact ⟨first ++ tail, Machine.Executes.next executed finished⟩⟩
    exact ⟨.bind context wrap, continued.append io _ _ _ _ _ _ (history.bind io _ _ wrap _ _)⟩

private theorem machine_execution_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) {Op : Type → Type} {σ : Type}
    (source : Machine Op σ α) (invoke : ∀ {β}, Op β → Script β)
    (operations : ∀ {β} (operation : Op β) before after result,
      io.execute (invoke operation).interpret before result after →
      Script.History io (invoke operation) before (.pure result) after)
    (prefixes : ∀ {β} (operation : Op β) before after,
      partialIO.progress (invoke operation).interpret before after →
      Script.Prefix io partialIO (invoke operation) before after)
    (initial : σ) (before after : world)
    (execution : Machine.EvaluatesPrefix io partialIO source
      (fun operation => (invoke operation).interpret) initial before after) :
    Script.Prefix io partialIO (.machine source invoke initial) before after := by
  induction execution with
  | @step state before after active =>
    have activeStep := program_interpret_prefix io partialIO (source.step state) invoke operations prefixes _ _ active
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    exact (activeStep.context io partialIO (.bind .hole (machineContinuation source invoke state)) _ _ _).prepend
      io partialIO _ _ _ _ _ expanded
  | @next state before middle next after returned executed resultEq rest ih =>
    rcases returned with ⟨observed, certificate⟩
    cases resultEq
    let returned : {value // ∃ trace, Executes (source.step state) trace value} := ⟨.inr next, certificate⟩
    have resultEq : returned.val = .inr next := rfl
    have stepHistory := program_interpret_history io (source.step state) invoke operations _ _ returned executed
    have expanded : Script.History io (.machine source invoke state) before
        (.bind (.program (source.step state) invoke) (machineContinuation source invoke state)) before :=
      .next .initial (.reduce (.machine source invoke state))
    have stepped := expanded.append io _ _ _ _ _ _ (stepHistory.bind io _ _ (machineContinuation source invoke state) _ _)
    have continued := Script.History.next stepped (.reduce (.bindPure returned (machineContinuation source invoke state)))
    dsimp only [machineContinuation, returned] at continued
    let wrap := fun (following : {value // ∃ trace, source.Executes next trace value}) =>
      Script.pure (α := {value : α // ∃ trace, source.Executes state trace value}) ⟨following.val, by
      obtain ⟨first, executed⟩ := returned.property
      obtain ⟨rest, finished⟩ := following.property
      exact ⟨first ++ rest, Machine.Executes.next (resultEq ▸ executed) finished⟩⟩
    exact (ih.context io partialIO (.bind .hole wrap) _ _ _).prepend io partialIO _ _ _ _ _ continued

/-- Finite IO observations retain the unique continuation above a suspended native call. -/
theorem Script.interpret_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.LoopBoundary io)
    (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (script : Script α) (before after : world)
    (progressed : partialIO.progress script.interpret before after) :
    Prefix io partialIO script before after := by
  induction script generalizing before after with
  | pure value =>
    have unchanged := partialIO.pure_inv progressed
    subst after
    exact .stopped .initial
  | bind action next ihAction ihNext =>
    rcases partialIO.bind_inv progressed with active | ⟨middle, returned, executed, active⟩
    · exact (ihAction _ _ active).context io partialIO (.bind .hole next) _ _ _
    · have prior := (interpret_history io runtime action _ _ returned executed).bind io _ _ next _ _
      have continued := History.next prior (.reduce (.bindPure returned next))
      exact (ihNext returned _ _ active).prepend io partialIO _ _ _ _ _ continued
  | native operation => exact .native operation Script.pure .initial (.native operation) progressed
  | auxiliary action => exact .auxiliary action Script.pure .initial (.auxiliary action) progressed
  | program source invoke ih =>
    exact program_interpret_prefix io partialIO source invoke
      (fun operation before after result executed => interpret_history io runtime (invoke operation) before after result executed)
      ih _ _ progressed
  | machine source invoke initial ih =>
    exact machine_execution_prefix io partialIO source invoke
      (fun operation before after result executed => interpret_history io runtime (invoke operation) before after result executed)
      ih _ _ _ (partialRuntime.unfolds source (fun operation => (invoke operation).interpret) initial _ _ progressed)

def readScript (side : Side) (descriptor : Fd) (maximum : UInt32) : Script (SysResult ByteArray) :=
  match ProcessGuard.Posix.validateFd descriptor with
  | .error error => .pure (.error error)
  | .ok () => .native (.read side descriptor maximum)

def writeOperation (side : Side) : WriteEffects.Operation α → Script α
  | .write descriptor bytes offset count =>
      .native (.write side descriptor bytes (USize.ofNat offset) (USize.ofNat count))

def writeScript (side : Side) (descriptor : Fd) (bytes : ByteArray) : Script (SysResult Unit) :=
  match ProcessGuard.Posix.validateFd descriptor with
  | .error error => .pure (.error error)
  | .ok () => .bind (.machine (WriteEffects.machine descriptor bytes) (writeOperation side) 0)
      fun checked => .pure checked.val

theorem read_source (side : Side) (descriptor : Fd) (maximum : UInt32) :
    (readScript side descriptor maximum).interpret = Posix.read descriptor maximum := by
  unfold readScript Posix.read
  split <;> simp_all only [Script.interpret, RawOperation.invoke]

theorem write_operation_source (side : Side) (operation : WriteEffects.Operation α) :
    (writeOperation side operation).interpret = WriteEffects.invoke operation := by
  cases operation
  rfl

theorem write_source (side : Side) (descriptor : Fd) (bytes : ByteArray) :
    (writeScript side descriptor bytes).interpret = Posix.writeAll descriptor bytes := by
  have invokeEq : (fun {α} (operation : WriteEffects.Operation α) => (writeOperation side operation).interpret) =
      @WriteEffects.invoke := by
    funext α operation
    exact write_operation_source side operation
  unfold writeScript Posix.writeAll
  split <;> simp_all only [Script.interpret]

def sendOperation : SendEffects.Operation α → Script α
  | .write descriptor bytes => writeScript .server descriptor bytes

def sendScript (descriptor : Fd) (response : Response) :
    Script (CustodyEffects.Checked (SendEffects.program descriptor response)) :=
  .program (SendEffects.program descriptor response) sendOperation

theorem send_source (descriptor : Fd) (response : Response) :
    (sendScript descriptor response).interpret =
      (SendEffects.program descriptor response).interpret SendEffects.invoke := by
  unfold sendScript Script.interpret
  congr 1
  funext α operation
  cases operation
  exact write_source .server _ _

def pidfdOperation (operation : PidfdEffects.Operation α) : Script α :=
  .auxiliary (PidfdEffects.invoke operation)

def closeScript (descriptor : Fd) : Script (SysResult Unit) :=
  match ProcessGuard.Posix.validateFd descriptor with
  | .error error => .pure (.error error)
  | .ok () => .auxiliary (Native.closeRaw descriptor)

def admissionOperation : AdmissionEffects.Operation α → Script α
  | .open group => .bind (.program (PidfdEffects.openLeader group.value) pidfdOperation) fun checked => .pure checked.val
  | .close descriptor => closeScript descriptor

def groupOperation : GroupEffects.Operation α → Script α
  | .signal entry signal => .bind (.program (PidfdEffects.signal entry.leaderHandle
      (match signal with | .term => .term | .kill => .kill)) pidfdOperation) fun checked => .pure checked.val
  | .probe entry => .bind (.program (PidfdEffects.probe entry.leaderHandle) pidfdOperation) fun checked => .pure checked.val
  | .close entry => closeScript entry.leaderHandle

theorem close_source (descriptor : Fd) : (closeScript descriptor).interpret = Posix.close descriptor := by
  unfold closeScript Posix.close
  split <;> simp_all only [Script.interpret]

theorem admission_operation_source (operation : AdmissionEffects.Operation α) :
    (admissionOperation operation).interpret = AdmissionEffects.invoke operation := by
  cases operation with
  | «open» group => rfl
  | close descriptor => exact close_source descriptor

theorem group_operation_source (operation : GroupEffects.Operation α) :
    (groupOperation operation).interpret = GroupEffects.invoke operation := by
  cases operation with
  | signal entry signal => rfl
  | probe entry => rfl
  | close entry => exact close_source entry.leaderHandle

def custodyOperation : CustodyEffects.Operation daemonPid α → Script α
  | .register inventory group => .program (AdmissionEffects.registerProgram inventory group) admissionOperation
  | .abort inventory token => .program (AdmissionEffects.abortProgram inventory token) admissionOperation
  | .signal inventory token signal => .program (GroupEffects.signalProgram inventory token signal) groupOperation
  | .release inventory token => .program (GroupEffects.releaseProgram inventory token) groupOperation
  | .send descriptor response => sendScript descriptor response

def custodyScript (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    Script (CustodyEffects.Checked (CustodyEffects.program descriptor inventory request)) :=
  .program (CustodyEffects.program descriptor inventory request) custodyOperation

theorem custody_operation_source (operation : CustodyEffects.Operation daemonPid α) :
    (custodyOperation operation).interpret = CustodyEffects.invoke operation := by
  cases operation <;>
    simp only [custodyOperation, Script.interpret, CustodyEffects.invoke,
      admission_operation_source, group_operation_source, send_source]

theorem custody_source (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    (custodyScript descriptor inventory request).interpret =
      (CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke := by
  simp only [custodyScript, Script.interpret, custody_operation_source]

def clockScript : Script (SysResult UInt64) :=
  .bind (.auxiliary IO.monoMsNow) fun now =>
    if now > Constants.unsignedInt64MaxNat then .pure (.error Errno.overflow)
    else .pure (.ok (UInt64.ofNat now))

theorem clock_source : clockScript.interpret = Posix.monotonicMilliseconds := by
  unfold clockScript Posix.monotonicMilliseconds Script.interpret
  congr 1
  funext now
  dsimp only
  split <;> simp_all only [Script.interpret]

def controlOperation : ControlEffects.Operation daemonPid α → Script α
  | .clock => clockScript
  | .send descriptor response => sendScript descriptor response
  | .custody descriptor inventory request => custodyScript descriptor inventory request

def controlScript (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    Script (CustodyEffects.Checked (ControlEffects.frame descriptor state bytes)) :=
  .program (ControlEffects.frame descriptor state bytes) controlOperation

theorem control_operation_source (operation : ControlEffects.Operation daemonPid α) :
    (controlOperation operation).interpret = ControlEffects.invoke operation := by
  cases operation with
  | clock => exact clock_source
  | send descriptor response => exact send_source _ _
  | custody descriptor inventory request => exact custody_source _ _ _

theorem control_source (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    (controlScript descriptor state bytes).interpret = ControlEffects.run descriptor state bytes := by
  simp only [controlScript, ControlEffects.run, Script.interpret, control_operation_source]

def framesOperation : ControlEffects.Frames.Operation daemonPid α → Script α
  | .dispatch descriptor state bytes => controlScript descriptor state bytes

def framesScript (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (frames : Array ByteArray) (index : Nat) :
    Script {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes (index, state) trace value} :=
  .machine (ControlEffects.Frames.machine descriptor frames) framesOperation (index, state)

theorem frames_operation_source (operation : ControlEffects.Frames.Operation daemonPid α) :
    (framesOperation operation).interpret = ControlEffects.Frames.invoke operation := by
  cases operation
  exact control_source _ _ _

theorem frames_source (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (frames : Array ByteArray) (index : Nat) :
    (framesScript descriptor state frames index).interpret = ControlEffects.Frames.run descriptor state frames index := by
  simp only [framesScript, ControlEffects.Frames.run, Script.interpret, frames_operation_source]

def receiveOperation : ControlEffects.Receive.Operation daemonPid α → Script α
  | .read descriptor maximum => readScript .server descriptor maximum
  | .frames descriptor state frames => framesScript descriptor state frames 0
  | .send descriptor response => sendScript descriptor response

def receiveScript (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid) :
    Script (CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)) :=
  .program (ControlEffects.Receive.program descriptor state) receiveOperation

theorem receive_operation_source (operation : ControlEffects.Receive.Operation daemonPid α) :
    (receiveOperation operation).interpret = ControlEffects.Receive.invoke operation := by
  cases operation with
  | read descriptor maximum => exact read_source .server _ _
  | frames descriptor state frames => exact frames_source _ _ _ _
  | send descriptor response => exact send_source _ _

theorem receive_source (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid) :
    (receiveScript descriptor state).interpret = ControlEffects.Receive.run descriptor state := by
  simp only [receiveScript, ControlEffects.Receive.run, Script.interpret, receive_operation_source]

def replyOperation : ReplyEffects.Operation α → Script α
  | .read descriptor => readScript .client descriptor 1

def replyScript (descriptor : Fd) :
    Script {value // ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace value} :=
  .machine (ReplyEffects.machine descriptor) replyOperation ResponseAccumulator.empty

theorem reply_operation_source (operation : ReplyEffects.Operation α) :
    (replyOperation operation).interpret = ReplyEffects.invoke operation := by
  cases operation
  exact read_source .client _ _

theorem reply_source (descriptor : Fd) :
    (replyScript descriptor).interpret = ReplyEffects.checked descriptor := by
  simp only [replyScript, ReplyEffects.checked, Script.interpret, reply_operation_source]

end Process.SessionScript
