module

public import Process.Guard.Registration
public import Process.Memory
import all Process.Guard.Registration
import all Process.Effect

public section

namespace Process.CustodyBorrowSource

open Process.Effect Process.Model.GuardedGroup Process.Guard.Registration

inductive Operation (α : Type) : Type → Type where
  | read : Operation α State
  | action : Operation α α

def program (registration : Registration) : Program (Operation α) (Except Error α) :=
  .call .read fun state =>
    match state.phase with
    | .tentative => .done (.error (.cannotOperateBeforeConfirm registration.processGroup))
    | .closed => .done (.error (.alreadyReleased registration.processGroup))
    | .registered => .call .action fun result => .done (.ok result)

def invoke (action : IO α) : Operation α β → Std.AtomicT State IO β
  | .read => get
  | .action => liftM action

def BodyProgresses (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world × State) : Prop :=
  prefixMemory.atomic.progress (Registration.withConfirmedBody registration action) before after

theorem body_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world × State)
    (progressed : BodyProgresses io partialIO memory prefixMemory registration action before after) :
    after.2 = before.2 ∧ (after.1 = before.1 ∨
      before.2.phase = .registered ∧ partialIO.progress action before.1 after.1) := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, state, read, continued⟩
  · have same := prefixMemory.get_inv reading
    cases same
    exact ⟨rfl, .inl rfl⟩
  · obtain ⟨sameState, unchanged⟩ := memory.get_inv read
    cases unchanged
    subst state
    split at continued
    · have same := prefixMemory.atomic.pure_inv continued
      cases same
      exact ⟨rfl, .inl rfl⟩
    · have same := prefixMemory.atomic.pure_inv continued
      cases same
      exact ⟨rfl, .inl rfl⟩
    · rename_i registered
      rcases prefixMemory.atomic.bind_inv continued with active | ⟨actedAt, result, acted, returned⟩
      · exact ⟨prefixMemory.lift_value active, .inr ⟨registered, prefixMemory.lift_inv active⟩⟩
      · have same := prefixMemory.atomic.pure_inv returned
        cases same
        have original := memory.lift_inv acted
        exact ⟨original.1, .inr ⟨registered, partialIO.returned original.2⟩⟩

def Prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world) : Prop :=
  registration.CustodyCell fun mutex =>
    prefixMemory.acquiring mutex before after ∨
      ∃ (first last : world) (initial : State),
        memory.enter mutex before first ∧ memory.contents mutex first initial ∧
        BodyProgresses io partialIO memory prefixMemory registration action (first, initial) (last, initial) ∧
        (last = first ∨ initial.phase = .registered ∧ partialIO.progress action first last) ∧
        prefixMemory.departing mutex last after

theorem with_confirmed_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world)
    (progressed : partialIO.progress (registration.withConfirmedCustody action) before after) :
    Prefix io partialIO memory prefixMemory registration action before after := by
  rcases prefixMemory.lock_inv progressed with acquiring | ⟨first, last, initial, final, entered, contents, body, leaving⟩
  · exact .inl acquiring
  · have classified := body_prefix io partialIO memory prefixMemory registration action _ _ body
    dsimp only at classified
    have sameState : final = initial := classified.1
    subst final
    exact .inr ⟨first, last, initial, entered, contents, body, classified.2, leaving⟩

theorem body_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world × State)
    (progressed : BodyProgresses io partialIO memory prefixMemory registration action before after) :
    Program.Prefix (program registration) memory.atomic prefixMemory.atomic (invoke action)
      before after := by
  rcases prefixMemory.atomic.bind_inv progressed with reading | ⟨readAt, state, read, continued⟩
  · exact .invoking [] .read before .here .nil reading
  · cases phase : state.phase <;> simp only [phase] at continued
    · have unchanged := prefixMemory.atomic.pure_inv continued
      cases unchanged
      exact .completed [⟨State, .read, state⟩] (.error (.cannotOperateBeforeConfirm registration.processGroup))
        (.call (by simp only [phase]; exact .done)) (.cons read .nil)
    · rcases prefixMemory.atomic.bind_inv continued with acting | ⟨actedAt, result, acted, returned⟩
      · exact .invoking [⟨State, .read, state⟩] .action readAt
          (.step (by simp only [phase]; exact .here)) (.cons read .nil) acting
      · have unchanged := prefixMemory.atomic.pure_inv returned
        cases unchanged
        exact .completed [⟨State, .read, state⟩, ⟨α, .action, result⟩] (.ok result)
          (.call (by simp only [phase]; exact .call .done)) (.cons read (.cons acted .nil))
    · have unchanged := prefixMemory.atomic.pure_inv continued
      cases unchanged
      exact .completed [⟨State, .read, state⟩] (.error (.alreadyReleased registration.processGroup))
        (.call (by simp only [phase]; exact .done)) (.cons read .nil)

theorem action_invocation_reads_registered (registration : Registration)
    (trace : List (Event (Operation α)))
    (invoked : Invokes (program registration) trace .action) :
    ∃ state : State, state.phase = .registered ∧ trace = [⟨State, .read, state⟩] := by
  cases invoked with
  | step remaining =>
    rename_i state
    cases phase : state.phase <;> simp only [phase] at remaining
    · cases remaining
    · cases remaining with
      | here => exact ⟨state, phase, rfl⟩
      | step impossible => cases impossible
    · cases remaining

theorem source_action_has_confirmed_state (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (registration : Registration) (action : IO α)
    (before atCall : world × State) (trace : List (Event (Operation α)))
    (invoked : Invokes (program registration) trace .action)
    (observed : Observes (fun first operation result last =>
      memory.atomic.execute (invoke action operation) first result last) before trace atCall) :
    before = atCall ∧ atCall.2.phase = .registered := by
  obtain ⟨state, registered, rfl⟩ := action_invocation_reads_registered registration trace invoked
  cases observed with
  | cons read rest =>
    cases rest
    obtain ⟨same, unchanged⟩ := memory.get_inv read
    cases unchanged
    exact ⟨rfl, same ▸ registered⟩

end Process.CustodyBorrowSource
