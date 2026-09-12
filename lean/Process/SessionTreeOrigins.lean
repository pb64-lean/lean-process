module

public import Process.InvocationLoopSource
public import Process.SessionNativeEntry
import all Process.InvocationTreeSource
import all Process.InvocationLoopSource
import all Process.SessionScript
import all Process.SessionOrigins
import all Process.SessionInterleaving

public section

namespace Process.SessionTreeOrigins

open Process.Effect Process.SessionDuplex Process.SessionScript Process.SessionInterleaving

private theorem loop_entered_has_source (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (machine : Machine Op state value) (invoke : ∀ {β}, Op β → IO β)
    (id : Nat) (initial : state) (target : RawOperation α) (token : Nat) (before calledAt : world)
    (entered : InvocationLoopSource.Entered io tree machine invoke target token calledAt id initial before) :
    ∃ (β : Type) (operation : Op β) (trace : List (Event Op)) (leaf : Nat) (enteredAt : world),
      machine.Invokes initial trace operation ∧
      Observes (fun first operation value last => io.execute (invoke operation) first value last) before trace enteredAt ∧
      tree.entered leaf (invoke operation) target token enteredAt calledAt := by
  induction entered with
  | here entered =>
    obtain ⟨β, operation, trace, leaf, enteredAt, path, selected⟩ := InvocationTreeSource.checked_entered_has_path
      io tree invoke _ _ _ calledAt target token entered
    obtain ⟨invoked, observed⟩ := path.observations io tree invoke _ _ _ trace operation leaf enteredAt
    exact ⟨β, operation, trace, leaf, enteredAt, .here invoked, observed, selected⟩
  | next returned actual continued rest ih =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree invoke _ _ _ _ returned actual
    obtain ⟨executed, observed⟩ := run.observations io tree invoke _ _ _ _ _ _
    rw [continued] at executed
    obtain ⟨β, operation, later, leaf, enteredAt, invoked, following, selected⟩ := ih
    exact ⟨β, operation, trace ++ later, leaf, enteredAt, .next executed invoked, observed.append following, selected⟩

/-- Source provenance follows the actual invocation tree. The primitive entry
interface is used only to distinguish native IO from auxiliary leaves. -/
theorem entered_has_raw_origin (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (side : Side) (entry : SessionNativeEntry.Boundary io side)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (source : Script α) (allowed : Only side source) (id : Nat)
    (target : RawOperation β) (token : Nat) (before calledAt : world)
    (entered : tree.entered id source.interpret target token before calledAt) :
    SessionOrigins.RawInvokes io source target before calledAt := by
  induction source generalizing id before calledAt with
  | pure value => exact False.elim (tree.pure_never entered)
  | native operation => exact entry.native_inv allowed (treeCalls entered)
  | auxiliary action => exact False.elim (entry.auxiliary_never allowed (treeCalls entered))
  | bind action next ihAction ihNext =>
    rcases tree.bind_entered entered with selected | ⟨middle, value, returned, selected⟩
    · exact .inl (ihAction allowed.1 _ _ _ selected)
    · exact .inr ⟨value, middle, tree.observed returned, ihNext value (allowed.2 value) _ _ _ selected⟩
  | program source invoke ih =>
    obtain ⟨γ, operation, trace, leaf, enteredAt, path, selected⟩ := InvocationTreeSource.checked_entered_has_path
      io tree (fun operation => (invoke operation).interpret) source id before calledAt target token entered
    obtain ⟨invoked, observed⟩ := path.observations io tree (fun operation => (invoke operation).interpret)
      source id before trace operation leaf enteredAt
    exact ⟨γ, operation, trace, enteredAt, invoked, observed, ih operation (allowed operation) leaf enteredAt calledAt selected⟩
  | machine source invoke initial ih =>
    obtain ⟨γ, operation, trace, leaf, enteredAt, invoked, observed, selected⟩ := loop_entered_has_source
      io tree source (fun operation => (invoke operation).interpret) id initial target token before calledAt
        (runtime.entered_unfolds source (fun operation => (invoke operation).interpret) id initial target token before calledAt entered)
    exact ⟨γ, operation, trace, enteredAt, invoked, observed, ih operation (allowed operation) leaf enteredAt calledAt selected⟩

end Process.SessionTreeOrigins
