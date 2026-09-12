module

public import Process.SourceEntry
import all Init.Data.Array.Basic

public section

namespace Process.ArrayEntrySource

open Process.Effect

private theorem loop_entry (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (invoke : ∀ {β}, Op β → IO β) (native : SourceEntry.Boundary io partialIO Op invoke)
    (xs : Array α) (body : (value : α) → value ∈ xs → σ → IO (ForInStep σ))
    (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (preserves : ∀ value member seed before after returned,
      io.execute (body value member seed) before returned after → relation before after)
    (remaining : Nat) (bounded : remaining ≤ xs.size) (seed : σ) (target : Op β)
    (before calledAt : world)
    (called : native.calls (Array.forIn'.loop xs body remaining bounded seed) target before calledAt) :
    ∃ value member seed enteredAt, relation before enteredAt ∧
      native.calls (body value member seed) target enteredAt calledAt := by
  induction remaining generalizing seed before with
  | zero => exact False.elim (native.pure_inv called)
  | succ remaining ih =>
    rcases native.bind_inv called with current | ⟨middle, returned, earlier, continued⟩
    · exact ⟨_, _, seed, before, reflexive _, current⟩
    · cases returned with
      | done value => exact False.elim (native.pure_inv continued)
      | yield value =>
        obtain ⟨value, member, seed, enteredAt, prior, selected⟩ := ih _ value middle continued
        exact ⟨value, member, seed, enteredAt, transitive _ _ _ (preserves _ _ _ _ _ _ earlier) prior, selected⟩

/-- An operation entered by an array loop belongs to one actual body invocation,
after the resource-preserving bodies that returned before it. -/
theorem entry_has_body (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (invoke : ∀ {β}, Op β → IO β) (native : SourceEntry.Boundary io partialIO Op invoke)
    (xs : Array α) (body : (value : α) → value ∈ xs → σ → IO (ForInStep σ))
    (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (preserves : ∀ value member seed before after returned,
      io.execute (body value member seed) before returned after → relation before after)
    (seed : σ) (target : Op β) (before calledAt : world)
    (called : native.calls (Array.forIn' xs seed body) target before calledAt) :
    ∃ value member seed enteredAt, relation before enteredAt ∧
      native.calls (body value member seed) target enteredAt calledAt :=
  loop_entry io partialIO invoke native xs body relation reflexive transitive preserves
    xs.size (Nat.le_refl _) seed target before calledAt called

private theorem loop_preserves (io : MonadSemantics IO world)
    (xs : Array α) (body : (value : α) → value ∈ xs → σ → IO (ForInStep σ))
    (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (preserves : ∀ value member seed before after returned,
      io.execute (body value member seed) before returned after → relation before after)
    (remaining : Nat) (bounded : remaining ≤ xs.size) (seed : σ)
    (before after : world) (returned : σ)
    (execution : io.execute (Array.forIn'.loop xs body remaining bounded seed) before returned after) :
    relation before after := by
  induction remaining generalizing seed before with
  | zero => cases (io.pure_inv execution).2; exact reflexive _
  | succ remaining ih =>
    obtain ⟨middle, current, first, rest⟩ := io.bind_inv execution
    have earlier := preserves _ _ _ _ _ _ first
    cases current with
    | done value => cases (io.pure_inv rest).2; exact earlier
    | yield value => exact transitive _ _ _ earlier (ih _ value middle rest)

theorem returned_bodies_preserve (io : MonadSemantics IO world)
    (xs : Array α) (body : (value : α) → value ∈ xs → σ → IO (ForInStep σ))
    (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (preserves : ∀ value member seed before after returned,
      io.execute (body value member seed) before returned after → relation before after)
    (seed : σ) (before after : world) (returned : σ)
    (execution : io.execute (Array.forIn' xs seed body) before returned after) : relation before after :=
  loop_preserves io xs body relation reflexive transitive preserves xs.size (Nat.le_refl _)
    seed before after returned execution

end Process.ArrayEntrySource
