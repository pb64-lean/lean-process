module

public import Process.RootGateSource

public section

namespace Process.RootReapingSource

open Process.Effect Process.Managed Process.Settlement Process.Ownership

inductive ReapCause where
  | wait
  | automaticDisposition

/-- A successful native reaping commit, even when its wrapper does not return. -/
structure ReapEvent where
  process : Nat
  pid : UInt32
  identity : Nat
  cause : ReapCause

structure NativeJournal (world : Type) (kernel : world → KernelState) where
  events : world → List ReapEvent
  ordered : world → world → Prop
  extendsJournal : ∀ {before after}, ordered before after → (events before).IsPrefix (events after)
  committed : ∀ {before after identity}, ordered before after →
    (kernel before).rootReaped identity = false → (kernel after).rootReaped identity = true →
      ∃ event ∈ (events after).drop (events before).length, event.identity = identity
  unreapedPid : ∀ {before after pid identity}, ordered before after →
    (kernel before).currentPid pid = some identity →
    (kernel before).rootReaped identity = false → (kernel after).rootReaped identity = false →
      (kernel after).currentPid pid = some identity

def ExcludesReaping (journal : NativeJournal world kernel) (identity : Nat) (before after : world) : Prop :=
  ∀ event ∈ (journal.events after).drop (journal.events before).length, event.identity ≠ identity

theorem ExcludesReaping.prefix (journal : NativeJournal world kernel) (identity : Nat)
    (before middle after : world) (ordered : journal.ordered middle after)
    (excluded : ExcludesReaping journal identity before after) :
    ExcludesReaping journal identity before middle := by
  intro event member
  exact excluded event (((journal.extendsJournal ordered).sublist.drop (journal.events before).length).subset member)

theorem interval_retains_original_identity (kernel : world → KernelState) (journal : NativeJournal world kernel)
    (pid : UInt32) (identity : Nat) (before after : world) (ordered : journal.ordered before after)
    (excluded : ExcludesReaping journal identity before after)
    (original : (kernel before).currentPid pid = some identity)
    (unreaped : (kernel before).rootReaped identity = false) :
    (kernel after).currentPid pid = some identity ∧ (kernel after).rootReaped identity = false := by
  have retained : (kernel after).rootReaped identity = false := by
    cases reaped : (kernel after).rootReaped identity with
    | false => rfl
    | true =>
      obtain ⟨event, member, same⟩ := journal.committed ordered unreaped reaped
      exact False.elim (excluded event member same)
  exact ⟨journal.unreapedPid ordered original unreaped retained, retained⟩

end Process.RootReapingSource
