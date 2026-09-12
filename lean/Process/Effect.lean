module

public section

/-!
Finite effectful control flow. Interpreters execute the same branches that the
kernel checks and return an erased certificate of the completed calls. Prefix
certificates also describe a call that throws, blocks, or never returns: safety
does not require termination of native operations or user callbacks.
-/

namespace Process.Effect

variable {Op : Type → Type} {α β σ : Type}

inductive Program (Op : Type → Type) (α : Type) where
  | done (value : α)
  | call {β : Type} (operation : Op β) (next : β → Program Op α)

structure Event (Op : Type → Type) where
  Result : Type
  operation : Op Result
  result : Result

inductive Executes : Program Op α → List (Event Op) → α → Prop where
  | done : Executes (.done value) [] value
  | call : Executes (next result) tail value →
      Executes (.call operation next) (⟨_, operation, result⟩ :: tail) value

/-- Completed calls preceding an invocation, including an invocation that hangs. -/
inductive Invokes : Program Op α → List (Event Op) → Op β → Prop where
  | here : Invokes (.call operation next) [] operation
  | step : Invokes (next result) tail operation →
      Invokes (.call first next) (⟨_, first, result⟩ :: tail) operation

theorem Invokes.advance (invocation : Invokes program trace operation) (result : β) :
    (∃ value, Executes program (trace ++ [⟨β, operation, result⟩]) value) ∨
      ∃ (γ : Type) (next : Op γ), Invokes program (trace ++ [⟨β, operation, result⟩]) next := by
  induction invocation with
  | @here operation next =>
    cases selected : next result with
    | done value => exact .inl ⟨value, .call (selected ▸ Executes.done)⟩
    | call following continuation => exact .inr ⟨_, following, .step (selected ▸ Invokes.here)⟩
  | step previous ih =>
    rcases ih with ⟨value, completed⟩ | ⟨γ, next, continued⟩
    · exact .inl ⟨value, .call completed⟩
    · exact .inr ⟨γ, next, .step continued⟩

/-- Predicate form avoids dependent equality between differently typed operations. -/
inductive InvokesWhere (wanted : ∀ {β}, Op β → Prop) :
    Program Op α → List (Event Op) → Prop where
  | here : wanted operation → InvokesWhere wanted (.call operation next) []
  | step : InvokesWhere wanted (next result) tail →
      InvokesWhere wanted (.call first next) (⟨_, first, result⟩ :: tail)

namespace Program

def bind (program : Program Op α) (next : α → Program Op β) : Program Op β :=
  match program with
  | .done value => next value
  | .call operation continuation =>
      .call operation fun result => bind (continuation result) next

instance : Monad (Program Op) where
  pure := .done
  bind := bind

def invoke (operation : Op α) : Program Op α := .call operation .done

@[expose] def All (predicate : ∀ {β}, Op β → Prop) : Program Op α → Prop
  | .done _ => True
  | .call operation next => predicate operation ∧ ∀ result, All predicate (next result)

theorem not_invokesWhere (predicate : ∀ {β}, Op β → Prop)
    (program : Program Op α) (all : program.All fun operation => ¬ predicate operation)
    (trace : List (Event Op)) : ¬ InvokesWhere predicate program trace := by
  intro invocation
  induction invocation with
  | here wanted => exact all.1 wanted
  | step _ ih => exact ih (all.2 _)

private def interpretFrom [Monad m]
    (invoke : ∀ {β}, Op β → m β) (root program : Program Op α)
    (certify : ∀ value, (∃ trace, Executes program trace value) →
      ∃ trace, Executes root trace value) :
    m {value : α // ∃ trace, Executes root trace value} :=
  match program with
  | .done value => pure ⟨value, certify value ⟨[], .done⟩⟩
  | .call operation next => do
      let result ← invoke operation
      interpretFrom invoke root (next result) fun value execution => by
        obtain ⟨trace, execution⟩ := execution
        exact certify value ⟨⟨_, operation, result⟩ :: trace, .call execution⟩

/-- No oracle or trace checker: the certificate follows the executed branch. -/
def interpret [Monad m] (invoke : ∀ {β}, Op β → m β)
    (program : Program Op α) :
    m {value : α // ∃ trace, Executes program trace value} :=
  interpretFrom invoke program program fun _ execution => execution

end Program

@[simp] theorem executes_done_iff :
    Executes (.done value : Program Op α) trace result ↔
      trace = [] ∧ result = value := by
  constructor
  · intro execution; cases execution; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done

theorem invokes_not_done : ¬ Invokes (.done value : Program Op α) trace operation := by
  intro invocation; cases invocation

/-- Finite-state interpretation of the individual returned native outcomes. -/
inductive Observes (step : ∀ {β}, σ → Op β → β → σ → Prop) :
    σ → List (Event Op) → σ → Prop where
  | nil : Observes step state [] state
  | cons : step before operation result middle →
      Observes step middle tail after →
      Observes step before (⟨_, operation, result⟩ :: tail) after

/-- Native outcome validity is separate from the library's control-flow proof. -/
theorem observes_preserves
    (step : ∀ {β}, σ → Op β → β → σ → Prop) (invariant : σ → Prop)
    (preserves : ∀ {β} {before after} {operation : Op β} {result},
      invariant before → step before operation result after → invariant after)
    (initial : invariant before) (observations : Observes step before trace after) :
    invariant after := by
  induction observations with
  | nil => exact initial
  | cons observation _ ih => exact ih (preserves initial observation)

theorem Observes.split (observation : Observes step before (first ++ rest) after) :
    ∃ middle, Observes step before first middle ∧ Observes step middle rest after := by
  induction first generalizing before with
  | nil => exact ⟨before, .nil, observation⟩
  | cons event first ih =>
      cases observation with
      | cons observed remaining =>
          obtain ⟨middle, prefixObserved, suffixObserved⟩ := ih remaining
          exact ⟨middle, .cons observed prefixObserved, suffixObserved⟩

theorem Observes.append (first : Observes step before left middle)
    (rest : Observes step middle right after) : Observes step before (left ++ right) after := by
  induction first with
  | nil => exact rest
  | cons observed remaining ih => exact .cons observed (ih rest)

theorem Program.observed_frames (relation : σ → σ → Prop)
    (reflexive : ∀ state, relation state state)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (program : Program Op α)
    (safe : program.All fun operation => ∀ before after result, native before operation result after → relation before after)
    (execution : Executes program trace result) (observed : Observes native before trace after) : relation before after := by
  induction execution generalizing before after with
  | done => cases observed; exact reflexive _
  | call remaining ih =>
    cases observed with
    | cons invoked observed => exact transitive _ _ _ (safe.1 _ _ _ invoked) (ih (safe.2 _) observed)

/--
The pure/bind operational laws required of an IO, BaseIO, or atomic-state
interpretation. These describe successful returned executions only; they do not
assert that native calls, callbacks, lock acquisition, or tasks terminate.
-/
structure MonadSemantics (m : Type → Type) [Monad m] (state : Type) where
  execute : {value : Type} → m value → state → value → state → Prop
  pure_inv : ∀ {value : Type} {returned expected : value} {before after : state},
    execute (pure expected) before returned after → returned = expected ∧ after = before
  bind_inv : ∀ {value result : Type} {action : m value} {next : value → m result}
    {before after : state} {returned : result},
    execute (action >>= next) before returned after →
      ∃ middle observed, execute action before observed middle ∧ execute (next observed) middle returned after

/-- Lifting a BaseIO action does not replace its action, result, or world transition. -/
structure BaseLiftBoundary (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world) : Prop where
  lift_inv : ∀ {value : Type} {action : BaseIO value} {before after : world} {returned : value},
    io.execute (liftM action) before returned after → base.execute action before returned after

theorem MonadSemantics.pure_bind_inv [Monad m] (semantics : MonadSemantics m world)
    (value : α) (next : α → m β) (before after : world) (returned : β)
    (execution : semantics.execute (pure value >>= next) before returned after) :
    semantics.execute (next value) before returned after := by
  obtain ⟨middle, observed, ran, continued⟩ := semantics.bind_inv execution
  obtain ⟨same, unchanged⟩ := semantics.pure_inv ran
  cases same
  cases unchanged
  exact continued

/-- Successful execution of an exception handler comes from the action or the selected handler. -/
structure CatchBoundary (m : Type → Type) [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m world) : Prop where
  catch_inv : ∀ {value : Type} {action : m value} {handler : IO.Error → m value}
    {before after : world} {returned : value},
    semantics.execute (tryCatch action handler) before returned after →
      semantics.execute action before returned after ∨
        ∃ failedAt error, semantics.execute (handler error) failedAt returned after

structure ExceptionBoundary (m : Type → Type) [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m world) where
  fails : {value : Type} → m value → world → IO.Error → world → Prop
  pure_never : ∀ {value : Type} {returned : value} {before after : world} {error},
    ¬ fails (pure returned) before error after
  bind_inv : ∀ {value result : Type} {action : m value} {next : value → m result}
    {before after : world} {error}, fails (action >>= next) before error after →
      fails action before error after ∨
        ∃ middle returned, semantics.execute action before returned middle ∧ fails (next returned) middle error after
  catch_inv : ∀ {value : Type} {action : m value} {handler : IO.Error → m value}
    {before after : world} {returned : value},
    semantics.execute (tryCatch action handler) before returned after →
      semantics.execute action before returned after ∨
        ∃ failedAt error, fails action before error failedAt ∧ semantics.execute (handler error) failedAt returned after

/-- Finite observations of an action, including observations before it returns. -/
structure PrefixSemantics (m : Type → Type) [Monad m]
    (semantics : MonadSemantics m world) where
  progress : {value : Type} → m value → world → world → Prop
  returned : ∀ {value : Type} {action : m value} {before after : world} {result},
    semantics.execute action before result after → progress action before after
  pure_inv : ∀ {value : Type} {result : value} {before after : world},
    progress (pure result) before after → after = before
  bind_inv : ∀ {value result : Type} {action : m value} {next : value → m result}
    {before after : world}, progress (action >>= next) before after →
      progress action before after ∨
        ∃ middle observed, semantics.execute action before observed middle ∧
          progress (next observed) middle after

structure PrefixCatchBoundary (m : Type → Type) [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m world) (partialIO : PrefixSemantics m semantics)
    (exceptions : ExceptionBoundary m semantics) : Prop where
  failed : ∀ {value : Type} {action : m value} {before after : world} {error},
    exceptions.fails action before error after → partialIO.progress action before after
  catch_inv : ∀ {value : Type} {action : m value} {handler : IO.Error → m value}
    {before after : world}, partialIO.progress (tryCatch action handler) before after →
      partialIO.progress action before after ∨
        ∃ failedAt error, exceptions.fails action before error failedAt ∧
          partialIO.progress (handler error) failedAt after

def PrefixSemantics.Frames [Monad m] {world : Type} {semantics : MonadSemantics m world}
    (partialIO : PrefixSemantics m semantics)
    (relation : world → world → Prop) (action : m α) : Prop :=
  ∀ before after, partialIO.progress action before after → relation before after

theorem PrefixSemantics.Frames.pure [Monad m] {world : Type} {semantics : MonadSemantics m world}
    (partialIO : PrefixSemantics m semantics)
    (relation : world → world → Prop) (reflexive : ∀ world, relation world world)
    (value : α) : partialIO.Frames relation (pure value) := by
  intro before after progressed
  exact partialIO.pure_inv progressed ▸ reflexive before

theorem PrefixSemantics.Frames.bind [Monad m] {world : Type} {semantics : MonadSemantics m world}
    (partialIO : PrefixSemantics m semantics)
    (relation : world → world → Prop)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (action : m α) (next : α → m β) (first : partialIO.Frames relation action)
    (rest : ∀ value, partialIO.Frames relation (next value)) : partialIO.Frames relation (action >>= next) := by
  intro before after progressed
  rcases partialIO.bind_inv progressed with firstPrefix | ⟨middle, value, ran, continued⟩
  · exact first before after firstPrefix
  · exact transitive before middle after (first before middle (partialIO.returned ran))
      (rest value middle after continued)

theorem PrefixSemantics.Frames.catching [Monad m] [MonadExceptOf IO.Error m]
    {world : Type} {semantics : MonadSemantics m world}
    (partialIO : PrefixSemantics m semantics) (exceptions : ExceptionBoundary m semantics)
    (catching : PrefixCatchBoundary m semantics partialIO exceptions)
    (relation : world → world → Prop)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (action : m α) (handler : IO.Error → m α) (first : partialIO.Frames relation action)
    (rest : ∀ error, partialIO.Frames relation (handler error)) : partialIO.Frames relation (tryCatch action handler) := by
  intro before after progressed
  rcases catching.catch_inv progressed with firstPrefix | ⟨middle, error, failed, continued⟩
  · exact first before after firstPrefix
  · exact transitive before middle after (first before middle (catching.failed failed))
      (rest error middle after continued)

theorem catch_error_success [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m world) (boundary : CatchBoundary m semantics)
    (action : m (Except error value)) (report : IO.Error → error)
    (before after : world) (returned : value)
    (execution : semantics.execute (tryCatch action (fun error => pure (.error (report error))))
      before (.ok returned) after) : semantics.execute action before (.ok returned) after := by
  rcases boundary.catch_inv execution with original | ⟨failedAt, error, handled⟩
  · exact original
  · cases (semantics.pure_inv handled).1

namespace Program

inductive Prefix [Monad m] (program : Program Op α) (semantics : MonadSemantics m world)
    (partialIO : PrefixSemantics m semantics) (invoke : ∀ {β}, Op β → m β)
    (before after : world) : Prop where
  | completed (trace : List (Event Op)) (result : α)
      (followed : Executes program trace result)
      (observed : Observes (fun first operation value last =>
        semantics.execute (invoke operation) first value last) before trace after)
  | invoking {β : Type} (trace : List (Event Op)) (operation : Op β) (atCall : world)
      (followed : Invokes program trace operation)
      (observed : Observes (fun first operation value last =>
        semantics.execute (invoke operation) first value last) before trace atCall)
      (progressed : partialIO.progress (invoke operation) atCall after)

private theorem interpretFrom_prefix [Monad m] (semantics : MonadSemantics m world)
    (partialIO : PrefixSemantics m semantics) (invoke : ∀ {β}, Op β → m β)
    (root program : Program Op α)
    (certify : ∀ value, (∃ trace, Executes program trace value) →
      ∃ trace, Executes root trace value)
    (before after : world)
    (progressed : partialIO.progress (Program.interpretFrom invoke root program certify) before after) :
    Prefix program semantics partialIO invoke before after := by
  induction program generalizing before after with
  | done value =>
      have unchanged := partialIO.pure_inv progressed
      subst after
      exact .completed [] value .done .nil
  | call operation next ih =>
      rcases partialIO.bind_inv progressed with active | ⟨middle, result, called, continued⟩
      · exact .invoking [] operation before .here .nil active
      · cases ih result _ middle after continued with
        | completed trace value followed observed =>
            exact .completed (⟨_, operation, result⟩ :: trace) value (.call followed) (.cons called observed)
        | invoking trace active atCall followed observed progressed =>
            exact .invoking (⟨_, operation, result⟩ :: trace) active atCall
              (.step followed) (.cons called observed) progressed

theorem interpret_prefix [Monad m] (semantics : MonadSemantics m world)
    (partialIO : PrefixSemantics m semantics) (invoke : ∀ {β}, Op β → m β)
    (program : Program Op α) (before after : world)
    (progressed : partialIO.progress (program.interpret invoke) before after) :
    Prefix program semantics partialIO invoke before after :=
  interpretFrom_prefix semantics partialIO invoke program program _ before after progressed

private theorem interpretFrom_frames [Monad m] (semantics : MonadSemantics m world)
    (partialIO : PrefixSemantics m semantics) (relation : world → world → Prop)
    (reflexive : ∀ world, relation world world)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (invoke : ∀ {β}, Op β → m β) (root program : Program Op α)
    (certify : ∀ value, (∃ trace, Executes program trace value) → ∃ trace, Executes root trace value)
    (safe : program.All fun operation => partialIO.Frames relation (invoke operation)) :
    partialIO.Frames relation (interpretFrom invoke root program certify) := by
  induction program with
  | done value => exact PrefixSemantics.Frames.pure partialIO relation reflexive _
  | call operation next ih =>
      exact PrefixSemantics.Frames.bind partialIO relation transitive _ _ safe.1
        (fun value => ih value _ (safe.2 value))

theorem interpret_frames [Monad m] (semantics : MonadSemantics m world)
    (partialIO : PrefixSemantics m semantics) (relation : world → world → Prop)
    (reflexive : ∀ world, relation world world)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (invoke : ∀ {β}, Op β → m β) (program : Program Op α)
    (safe : program.All fun operation => partialIO.Frames relation (invoke operation)) :
    partialIO.Frames relation (program.interpret invoke) :=
  interpretFrom_frames semantics partialIO relation reflexive transitive invoke program program _ safe

private theorem interpretFrom_refines [Monad m] (semantics : MonadSemantics m σ)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (root program : Program Op α)
    (certify : ∀ value, (∃ trace, Executes program trace value) → ∃ trace, Executes root trace value)
    (before after : σ) (returned : {value : α // ∃ trace, Executes root trace value})
    (execution : semantics.execute (interpretFrom invoke root program certify) before returned after) :
    ∃ trace, Executes program trace returned.val ∧ Observes native before trace after := by
  induction program generalizing before after with
  | done value =>
      obtain ⟨equal, states⟩ := semantics.pure_inv execution
      cases equal
      cases states
      exact ⟨[], .done, .nil⟩
  | call operation next ih =>
      obtain ⟨middle, value, invoked, continued⟩ := semantics.bind_inv execution
      obtain ⟨trace, followed, observed⟩ := ih value _ middle after continued
      exact ⟨⟨_, operation, value⟩ :: trace, .call followed, .cons (leaf invoked) observed⟩

/--
Actual interpreter execution under individual native-call refinements yields an
observed trace, not merely an arbitrary execution certificate for its result.
-/
theorem interpret_refines [Monad m] (semantics : MonadSemantics m σ)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (program : Program Op α) (before after : σ)
    (returned : {value : α // ∃ trace, Executes program trace value})
    (execution : semantics.execute (program.interpret invoke) before returned after) :
    ∃ trace, Executes program trace returned.val ∧ Observes native before trace after :=
  interpretFrom_refines semantics native invoke leaf program program _ before after returned execution

theorem interpretValue_refines [Monad m] (semantics : MonadSemantics m σ)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (program : Program Op α) (before after : σ) (returned : α)
    (execution : semantics.execute
      (do pure (← program.interpret invoke).val) before returned after) :
    ∃ trace, Executes program trace returned ∧ Observes native before trace after := by
  obtain ⟨middle, certified, interpreted, projected⟩ := semantics.bind_inv execution
  obtain ⟨value, state⟩ := semantics.pure_inv projected
  cases value
  cases state
  exact interpret_refines semantics native invoke leaf program before _ certified interpreted

private theorem interpretFrom_exception [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m σ) (exceptions : ExceptionBoundary m semantics)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (root program : Program Op α)
    (certify : ∀ value, (∃ trace, Executes program trace value) → ∃ trace, Executes root trace value)
    (before after : σ) (error : IO.Error)
    (failed : exceptions.fails (interpretFrom invoke root program certify) before error after) :
    ∃ (β : Type) (operation : Op β) (trace : List (Event Op)) (failedAt : σ),
      Invokes program trace operation ∧ Observes native before trace failedAt ∧
        exceptions.fails (invoke operation) failedAt error after := by
  induction program generalizing before after with
  | done value => exact False.elim (exceptions.pure_never failed)
  | call operation next ih =>
    rcases exceptions.bind_inv failed with failedHere | ⟨middle, returned, ran, continued⟩
    · exact ⟨_, operation, [], before, .here, .nil, failedHere⟩
    · obtain ⟨β, failedOperation, trace, failedAt, invoked, observed, failed⟩ := ih returned _ middle after continued
      exact ⟨β, failedOperation, ⟨_, operation, returned⟩ :: trace, failedAt,
        .step invoked, .cons (leaf ran) observed, failed⟩

theorem interpret_exception [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m σ) (exceptions : ExceptionBoundary m semantics)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (program : Program Op α) (before after : σ) (error : IO.Error)
    (failed : exceptions.fails (program.interpret invoke) before error after) :
    ∃ (β : Type) (operation : Op β) (trace : List (Event Op)) (failedAt : σ),
      Invokes program trace operation ∧ Observes native before trace failedAt ∧
        exceptions.fails (invoke operation) failedAt error after :=
  interpretFrom_exception semantics exceptions native invoke leaf program program _ before after error failed

theorem interpretValue_exception [Monad m] [MonadExceptOf IO.Error m]
    (semantics : MonadSemantics m σ) (exceptions : ExceptionBoundary m semantics)
    (native : ∀ {β}, σ → Op β → β → σ → Prop) (invoke : ∀ {β}, Op β → m β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (program : Program Op α) (before after : σ) (error : IO.Error)
    (failed : exceptions.fails (do pure (← program.interpret invoke).val) before error after) :
    ∃ (β : Type) (operation : Op β) (trace : List (Event Op)) (failedAt : σ),
      Invokes program trace operation ∧ Observes native before trace failedAt ∧
        exceptions.fails (invoke operation) failedAt error after := by
  rcases exceptions.bind_inv failed with failed | ⟨middle, returned, ran, impossible⟩
  · exact interpret_exception semantics exceptions native invoke leaf program before after error failed
  · exact False.elim (exceptions.pure_never impossible)

end Program

/-- A possibly nonterminating loop with finite, checked steps. -/
structure Machine (Op : Type → Type) (σ α : Type) where
  step : σ → Program Op (Sum α σ)

namespace Machine

inductive Executes (machine : Machine Op σ α) :
    σ → List (Event Op) → α → Prop where
  | done : Process.Effect.Executes (machine.step state) trace (.inl value) →
      Executes machine state trace value
  | next : Process.Effect.Executes (machine.step state) first (.inr next) →
      Executes machine next rest value →
      Executes machine state (first ++ rest) value

/-- An arbitrary number of completed loop iterations followed by one invocation. -/
inductive Invokes (machine : Machine Op σ α) :
    σ → List (Event Op) → Op β → Prop where
  | here : Process.Effect.Invokes (machine.step state) trace operation →
      Invokes machine state trace operation
  | next : Process.Effect.Executes (machine.step state) first (.inr next) →
      Invokes machine next rest operation →
      Invokes machine state (first ++ rest) operation

private partial def interpretFrom
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β)
    (root state : σ)
    (certify : ∀ value, (∃ trace, machine.Executes state trace value) →
      ∃ trace, machine.Executes root trace value) :
    IO {value : α // ∃ trace, machine.Executes root trace value} := do
  let result ← (machine.step state).interpret invoke
  match returned : result.val with
  | .inl value =>
      pure ⟨value, certify value (by
        obtain ⟨trace, execution⟩ := result.property
        rw [returned] at execution
        exact ⟨trace, .done execution⟩)⟩
  | .inr next =>
      interpretFrom machine invoke root next fun value continuation => by
        obtain ⟨first, execution⟩ := result.property
        obtain ⟨rest, continuation⟩ := continuation
        rw [returned] at execution
        exact certify value ⟨first ++ rest, .next execution continuation⟩

/-- Partial only in termination; every returned value carries a finite derivation. -/
def interpret (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β)
    (initial : σ) : IO {value : α // ∃ trace, machine.Executes initial trace value} :=
  interpretFrom machine invoke initial initial fun _ execution => execution

/-- Actual IO step executions, with no claims about what any operation means. -/
inductive Evaluates (semantics : MonadSemantics IO world)
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β) :
    σ → world → α → world → Prop where
  | done (returned : {value // ∃ trace, Process.Effect.Executes (machine.step state) trace value}) :
      semantics.execute ((machine.step state).interpret invoke) before returned after →
      returned.val = .inl value → Evaluates semantics machine invoke state before value after
  | next (returned : {value // ∃ trace, Process.Effect.Executes (machine.step state) trace value}) :
      semantics.execute ((machine.step state).interpret invoke) before returned middle →
      returned.val = .inr next → Evaluates semantics machine invoke next middle value after →
      Evaluates semantics machine invoke state before value after

/--
Operational adequacy of the generic partial interpreter's recursive unfolding.
This is a compiler/runtime boundary, not a library callback contract: the field
mentions neither native observations nor any ownership property. It concerns
returned executions only and makes no fairness or termination assertion.
-/
structure LoopBoundary (semantics : MonadSemantics IO world) : Prop where
  unfolds : ∀ {Op : Type → Type} {state value : Type} (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (before after : world)
    (returned : {result // ∃ trace, machine.Executes initial trace result}),
    semantics.execute (machine.interpret invoke initial) before returned after →
      Evaluates semantics machine invoke initial before returned.val after

inductive EvaluatesPrefix (semantics : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO semantics)
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β) :
    σ → world → world → Prop where
  | step : partialIO.progress ((machine.step state).interpret invoke) before after →
      EvaluatesPrefix semantics partialIO machine invoke state before after
  | next (returned : {value // ∃ trace, Process.Effect.Executes (machine.step state) trace value}) :
      semantics.execute ((machine.step state).interpret invoke) before returned middle →
      returned.val = .inr next → EvaluatesPrefix semantics partialIO machine invoke next middle after →
      EvaluatesPrefix semantics partialIO machine invoke state before after

/-- Finite runtime unfolding for a generic loop that may still be running. -/
structure PrefixLoopBoundary (semantics : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO semantics) : Prop where
  unfolds : ∀ {Op : Type → Type} {state value : Type} (machine : Machine Op state value)
    (invoke : ∀ {β}, Op β → IO β) (initial : state) (before after : world),
    partialIO.progress (machine.interpret invoke initial) before after →
      EvaluatesPrefix semantics partialIO machine invoke initial before after

theorem interpret_frames (semantics : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO semantics) (runtime : PrefixLoopBoundary semantics partialIO)
    (relation : world → world → Prop) (reflexive : ∀ world, relation world world)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β)
    (safe : ∀ state, (machine.step state).All fun operation => partialIO.Frames relation (invoke operation))
    (initial : σ) : partialIO.Frames relation (machine.interpret invoke initial) := by
  intro before after progressed
  have history := runtime.unfolds machine invoke initial before after progressed
  clear progressed
  have stepFrame := fun state => Program.interpret_frames semantics partialIO relation reflexive transitive
    invoke (machine.step state) (safe state)
  induction history with
  | step progressed => exact stepFrame _ _ _ progressed
  | next returned executed _ rest ih =>
      exact transitive _ _ _ (stepFrame _ _ _ (partialIO.returned executed)) ih

theorem evaluates_refines (semantics : MonadSemantics IO world)
    (native : ∀ {β}, world → Op β → β → world → Prop)
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (execution : Evaluates semantics machine invoke initial before returned after) :
    ∃ trace, machine.Executes initial trace returned ∧ Observes native before trace after := by
  induction execution with
  | done result executed value =>
      obtain ⟨trace, followed, observed⟩ :=
        Program.interpret_refines semantics native invoke leaf _ _ _ _ executed
      rw [value] at followed
      exact ⟨trace, .done followed, observed⟩
  | next result executed value remaining ih =>
      obtain ⟨first, followed, observed⟩ :=
        Program.interpret_refines semantics native invoke leaf _ _ _ _ executed
      obtain ⟨rest, continued, restObserved⟩ := ih
      rw [value] at followed
      exact ⟨first ++ rest, .next followed continued, observed.append restObserved⟩

/-- Generic loop unfolding plus individual native meanings yields the actual observed history. -/
theorem interpret_refines (semantics : MonadSemantics IO world)
    (runtime : LoopBoundary semantics)
    (native : ∀ {β}, world → Op β → β → world → Prop)
    (machine : Machine Op σ α) (invoke : ∀ {β}, Op β → IO β)
    (leaf : ∀ {β} {operation : Op β} {before after value},
      semantics.execute (invoke operation) before value after → native before operation value after)
    (initial : σ) (before after : world)
    (returned : {result // ∃ trace, machine.Executes initial trace result})
    (execution : semantics.execute (machine.interpret invoke initial) before returned after) :
    ∃ trace, machine.Executes initial trace returned.val ∧ Observes native before trace after :=
  evaluates_refines semantics native machine invoke leaf
    (runtime.unfolds machine invoke initial before after returned execution)

end Machine

namespace TaskEffects

/-- Native task boundaries retain the exact supplied IO action and returned task. -/
inductive Operation (value : Type) : Type → Type where
  | start (action : IO value) : Operation value (Task (Except IO.Error value))
  | join (task : Task (Except IO.Error value)) : Operation value (Except IO.Error value)

def invoke : {β : Type} → Operation α β → BaseIO β
  | _, .start action => IO.asTask action Task.Priority.dedicated
  | _, .join task => IO.wait task

def startProgram (action : IO α) : Program (Operation α) (Task (Except IO.Error α)) :=
  .call (.start action) .done

def joinProgram (task : Task (Except IO.Error α)) : Program (Operation α) (Except IO.Error α) :=
  .call (.join task) .done

theorem start_exact (action : IO α) (task : Task (Except IO.Error α))
    (trace : List (Event (Operation α))) (execution : Executes (startProgram action) trace task) :
    trace = [⟨_, .start action, task⟩] := by
  cases execution with | call execution => cases execution; rfl

theorem join_exact (task : Task (Except IO.Error α)) (result : Except IO.Error α)
    (trace : List (Event (Operation α))) (execution : Executes (joinProgram task) trace result) :
    trace = [⟨_, .join task, result⟩] := by
  cases execution with | call execution => cases execution; rfl

theorem join_io_native (base : MonadSemantics BaseIO world)
    (task : Task (Except IO.Error α)) (before after : world)
    (returned : {result // ∃ trace, Executes (joinProgram task) trace result})
    (execution : base.execute ((joinProgram task).interpret invoke) before returned after) :
    base.execute (IO.wait task) before returned.val after := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines base
    (fun before operation result after => base.execute (invoke operation) before result after)
    invoke (fun executed => executed) (joinProgram task) before after returned execution
  rw [join_exact task returned.val trace followed] at observed
  cases observed with
  | cons joined rest => cases rest; exact joined

/--
Task identity and successful join semantics. `origin` is a runtime relation for
the exact task object, supplied action, and launch world. A successful join
exposes an execution of that action, not an arbitrary value with the same type.
Scheduling and resource frames are separate premises at the use site.
-/
structure Boundary (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world) where
  origin : {value : Type} → Task (Except IO.Error value) → IO value → world → Prop
  begins : {value : Type} → Task (Except IO.Error value) → IO value → world → world → Prop
  finishes : {value : Type} → Task (Except IO.Error value) → world → world → Prop
  starts : ∀ {value : Type} {action : IO value} {before after : world}
    {task : Task (Except IO.Error value)},
    base.execute (IO.asTask action Task.Priority.dedicated) before task after →
      origin task action before
  joins : ∀ {value : Type} {action : IO value} {initial before after : world}
    {task : Task (Except IO.Error value)} {returned : value},
    origin task action initial → base.execute (IO.wait task) before (.ok returned) after →
      ∃ workerBefore workerAfter, begins task action initial workerBefore ∧
        finishes task workerAfter after ∧ io.execute action workerBefore returned workerAfter

/-- Task creation may execute a finite prefix of the submitted action before returning. -/
structure StartBoundary (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) where
  administrative : world → world → Prop
  schedules : ∀ {value : Type} {action : IO value} {before after : world}
    {task : Task (Except IO.Error value)},
    base.execute (IO.asTask action Task.Priority.dedicated) before task after →
      administrative before after ∨
        ∃ enqueued yielded, administrative before enqueued ∧
          partialIO.progress action enqueued yielded ∧ administrative yielded after

theorem start_io_native (base : MonadSemantics BaseIO world) (action : IO α)
    (before after : world)
    (returned : {task : Task (Except IO.Error α) // ∃ trace, Executes (startProgram action) trace task})
    (execution : base.execute ((startProgram action).interpret invoke) before returned after) :
    base.execute (IO.asTask action Task.Priority.dedicated) before returned.val after := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines base
    (fun before operation result after => base.execute (invoke operation) before result after)
    invoke (fun executed => executed) (startProgram action) before after returned execution
  rw [start_exact action returned.val trace followed] at observed
  cases observed with
  | cons started rest => cases rest; exact started

theorem start_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (scheduler : StartBoundary base io partialIO)
    (relation : world → world → Prop)
    (transitive : ∀ before middle after, relation before middle → relation middle after → relation before after)
    (administrative : ∀ before after, scheduler.administrative before after → relation before after)
    (action : IO α) (safe : partialIO.Frames relation action)
    (before after : world) (task : Task (Except IO.Error α))
    (execution : base.execute (IO.asTask action Task.Priority.dedicated) before task after) : relation before after := by
  rcases scheduler.schedules execution with idle | ⟨enqueued, yielded, enqueue, progressed, resume⟩
  · exact administrative before after idle
  · exact transitive before enqueued after (administrative before enqueued enqueue)
      (transitive enqueued yielded after (safe enqueued yielded progressed) (administrative yielded after resume))

theorem start_io_has_origin (base : MonadSemantics BaseIO world)
    (io : MonadSemantics IO world) (boundary : Boundary base io) (action : IO α)
    (before after : world)
    (returned : {task : Task (Except IO.Error α) // ∃ trace, Executes (startProgram action) trace task})
    (execution : base.execute ((startProgram action).interpret invoke) before returned after) :
    boundary.origin returned.val action before := by
  let native : {β : Type} → world → Operation α β → β → world → Prop :=
    fun first operation value _ => match operation with
      | .start actual => boundary.origin value actual first
      | .join _ => True
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines base native invoke
    (fun {_} {operation} {first} {last} {value} executed => by
      cases operation with
      | start actual =>
          exact boundary.starts executed
      | join task => trivial) (startProgram action) before after returned execution
  rw [start_exact action returned.val trace followed] at observed
  cases observed with
  | cons started rest => cases rest; exact started

theorem join_io_has_execution (base : MonadSemantics BaseIO world)
    (io : MonadSemantics IO world) (boundary : Boundary base io) (action : IO α)
    (task : Task (Except IO.Error α)) (initial before after : world) (value : α)
    (returned : {result : Except IO.Error α // ∃ trace, Executes (joinProgram task) trace result})
    (origin : boundary.origin task action initial) (result : returned.val = .ok value)
    (execution : base.execute ((joinProgram task).interpret invoke) before returned after) :
    ∃ workerBefore workerAfter, io.execute action workerBefore value workerAfter := by
  let native : {β : Type} → world → Operation α β → β → world → Prop :=
    fun first operation value last => base.execute (invoke operation) first value last
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines base native invoke
    (fun executed => executed) (joinProgram task) before after returned execution
  rw [join_exact task returned.val trace followed] at observed
  cases observed with
  | cons joined rest =>
      cases rest
      rw [result] at joined
      obtain ⟨workerBefore, workerAfter, _, _, ran⟩ := boundary.joins origin joined
      exact ⟨workerBefore, workerAfter, ran⟩

theorem join_io_has_history (base : MonadSemantics BaseIO world)
    (io : MonadSemantics IO world) (boundary : Boundary base io) (action : IO α)
    (task : Task (Except IO.Error α)) (initial before after : world) (value : α)
    (returned : {result : Except IO.Error α // ∃ trace, Executes (joinProgram task) trace result})
    (origin : boundary.origin task action initial) (result : returned.val = .ok value)
    (execution : base.execute ((joinProgram task).interpret invoke) before returned after) :
    ∃ workerBefore workerAfter, boundary.begins task action initial workerBefore ∧
      boundary.finishes task workerAfter after ∧ io.execute action workerBefore value workerAfter := by
  let native : {β : Type} → world → Operation α β → β → world → Prop :=
    fun first operation value last => base.execute (invoke operation) first value last
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines base native invoke
    (fun executed => executed) (joinProgram task) before after returned execution
  rw [join_exact task returned.val trace followed] at observed
  cases observed with
  | cons joined rest =>
      cases rest
      rw [result] at joined
      exact boundary.joins origin joined

end TaskEffects

end Process.Effect
