module

public import Process.SessionOrigins
import all Process.Effect
import all Process.SessionScript
import all Process.SessionOrigins
import all Process.SessionInterleaving

public section

namespace Process.SessionNativeEntry

open Process.Effect Process.SessionDuplex Process.SessionScript Process.SessionInterleaving

/-- A direct native child entry during a generic loop's current iteration,
after any number of returned iterations. -/
inductive LoopEntry (io : MonadSemantics IO world)
    (calls : {α β : Type} → IO α → RawOperation β → Nat → world → world → Prop)
    {Op : Type → Type} (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (target : RawOperation result) (token : Nat) : state → world → world → Prop where
  | step : calls ((machine.step current).interpret invoke) target token before calledAt →
      LoopEntry io calls machine invoke target token current before calledAt
  | next (returned : {value // ∃ trace, Executes (machine.step current) trace value}) :
      io.execute ((machine.step current).interpret invoke) before returned middle →
      returned.val = .inr following →
      LoopEntry io calls machine invoke target token following middle calledAt →
      LoopEntry io calls machine invoke target token current before calledAt

/-- Native call-entry semantics for pure/bind and primitive leaves. The loop
law concerns only the generic partial interpreter's source unfolding. -/
structure Boundary (io : MonadSemantics IO world) (side : Side) where
  calls : {α β : Type} → IO α → RawOperation β → Nat → world → world → Prop
  pure_inv : ∀ {α β : Type} {value : α} {target : RawOperation β} {token before calledAt},
    ¬ calls (pure value) target token before calledAt
  bind_inv : ∀ {α β γ : Type} {action : IO α} {next : α → IO β} {target : RawOperation γ}
      {token before calledAt},
    calls (action >>= next) target token before calledAt →
      calls action target token before calledAt ∨
        ∃ middle returned, io.execute action before returned middle ∧ calls (next returned) target token middle calledAt
  native_inv : ∀ {α β : Type} {operation : RawOperation α} {target : RawOperation β} {token before calledAt},
    operation.side = side → calls operation.invoke target token before calledAt →
      (⟨β, target⟩ : Sigma RawOperation) = ⟨α, operation⟩ ∧ before = calledAt
  auxiliary_never : ∀ {α β : Type} {action : IO α} {target : RawOperation β} {token before calledAt},
    AuxiliaryPrimitive action → ¬ calls action target token before calledAt
  loop_unfolds : ∀ {Op : Type → Type} {state value result : Type} (machine : Machine Op state value)
      (invoke : ∀ {β}, Op β → IO β) (initial : state) (target : RawOperation result) (token : Nat)
      (before calledAt : world),
    calls (machine.interpret invoke initial) target token before calledAt →
      LoopEntry io calls machine invoke target token initial before calledAt

private theorem program_entry_from (io : MonadSemantics IO world) (side : Side) (native : Boundary io side)
    {Op : Type → Type} (invoke : ∀ {β}, Op β → IO β) (source root : Program Op α)
    (certify : ∀ value, (∃ trace, Executes source trace value) → ∃ trace, Executes root trace value)
    (target : RawOperation β) (token : Nat) (before calledAt : world)
    (called : native.calls (Program.interpretFrom invoke root source certify) target token before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (enteredAt : world),
      Invokes source trace operation ∧
      Observes (fun {α} first (operation : Op α) returned last => io.execute (invoke operation) first returned last)
        before trace enteredAt ∧ native.calls (invoke operation) target token enteredAt calledAt := by
  induction source generalizing before calledAt with
  | done value => exact False.elim (native.pure_inv called)
  | call operation next ih =>
    rcases native.bind_inv called with selected | ⟨middle, returned, earlier, continued⟩
    · exact ⟨_, operation, [], before, .here, .nil, selected⟩
    · obtain ⟨γ, operation, trace, enteredAt, selected, observed, nested⟩ := ih returned _ middle calledAt continued
      exact ⟨γ, operation, _ :: trace, enteredAt, .step selected, .cons earlier observed, nested⟩

theorem program_entry (io : MonadSemantics IO world) (side : Side) (native : Boundary io side)
    {Op : Type → Type} (invoke : ∀ {β}, Op β → IO β) (source : Program Op α)
    (target : RawOperation β) (token : Nat) (before calledAt : world)
    (called : native.calls (source.interpret invoke) target token before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (enteredAt : world),
      Invokes source trace operation ∧
      Observes (fun {α} first (operation : Op α) returned last => io.execute (invoke operation) first returned last)
        before trace enteredAt ∧ native.calls (invoke operation) target token enteredAt calledAt :=
  program_entry_from io side native invoke source source (fun _ executed => executed) target token before calledAt called

theorem loop_entry (io : MonadSemantics IO world) (side : Side) (native : Boundary io side)
    {Op : Type → Type} (source : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (initial : state) (target : RawOperation result) (token : Nat) (before calledAt : world)
    (called : LoopEntry io native.calls source invoke target token initial before calledAt) :
    ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (enteredAt : world),
      source.Invokes initial trace operation ∧
      Observes (fun {α} first (operation : Op α) returned last => io.execute (invoke operation) first returned last)
        before trace enteredAt ∧ native.calls (invoke operation) target token enteredAt calledAt := by
  induction called with
  | step selected =>
    obtain ⟨γ, operation, trace, enteredAt, invoked, observed, nested⟩ :=
      program_entry io side native invoke _ target token _ _ selected
    exact ⟨γ, operation, trace, enteredAt, .here invoked, observed, nested⟩
  | next returned executed advanced remaining ih =>
    obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
      (fun first operation result last => io.execute (invoke operation) first result last) invoke
      (fun executed => executed) _ _ _ returned executed
    rw [advanced] at followed
    obtain ⟨γ, operation, rest, enteredAt, invoked, following, nested⟩ := ih
    exact ⟨γ, operation, trace ++ rest, enteredAt, .next followed invoked, observed.append following, nested⟩

/-- Typed native entry provenance is derived by induction over the exact source
interpreter, rather than equating IO actions that happen to share a result type. -/
theorem entry_has_raw_origin (io : MonadSemantics IO world) (side : Side) (native : Boundary io side)
    (source : Script α) (allowed : Only side source) (target : RawOperation β) (token : Nat)
    (before calledAt : world)
    (called : native.calls source.interpret target token before calledAt) :
    SessionOrigins.RawInvokes io source target before calledAt := by
  induction source generalizing before calledAt with
  | pure value => exact False.elim (native.pure_inv called)
  | native operation => exact native.native_inv allowed called
  | auxiliary action => exact False.elim (native.auxiliary_never allowed called)
  | bind action next ihAction ihNext =>
    rcases native.bind_inv called with first | ⟨middle, returned, earlier, continued⟩
    · exact .inl (ihAction allowed.1 _ _ first)
    · exact .inr ⟨returned, middle, earlier, ihNext returned (allowed.2 returned) _ _ continued⟩
  | program source invoke ih =>
    obtain ⟨γ, operation, trace, enteredAt, invoked, observed, nested⟩ :=
      program_entry io side native (fun operation => (invoke operation).interpret) source target token before calledAt called
    exact ⟨γ, operation, trace, enteredAt, invoked, observed, ih operation (allowed operation) _ _ nested⟩
  | machine source invoke initial ih =>
    obtain ⟨γ, operation, trace, enteredAt, invoked, observed, nested⟩ := loop_entry io side native source
      (fun operation => (invoke operation).interpret) initial target token before calledAt
      (native.loop_unfolds source (fun operation => (invoke operation).interpret) initial target token before calledAt called)
    exact ⟨γ, operation, trace, enteredAt, invoked, observed, ih operation (allowed operation) _ _ nested⟩

end Process.SessionNativeEntry
