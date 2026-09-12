module

public import Process.SessionNativeEntry
import all Process.SessionDuplex
import all Process.SessionInterleaving

public section

namespace Process.SessionChronology

open Process.Effect Process.SessionDuplex Process.SessionInterleaving

/-- Call markers and commits are separate events. A failed or still-active
call may already have committed bytes. -/
inductive Event (world : Type) where
  | rawBegin {α : Type} (operation : RawOperation α) (token task : Nat) (calledAt : world)
  | rawCommit {α : Type} (operation : RawOperation α) (token : Nat) (result : α) (before after : world)
  | rawReturn {α : Type} (operation : RawOperation α) (token : Nat) (result : α) (returnedAt : world)
  | rawFailed {α : Type} (operation : RawOperation α) (token : Nat) (error : IO.Error) (failedAt : world)
  | auxiliaryBegin {α : Type} (side : Side) (action : IO α) (token task : Nat) (calledAt : world)
  | auxiliaryCommit {α : Type} (side : Side) (action : IO α) (token : Nat) (result : α) (before after : world)
  | auxiliaryReturn {α : Type} (side : Side) (action : IO α) (token : Nat) (result : α) (returnedAt : world)
  | auxiliaryFailed {α : Type} (side : Side) (action : IO α) (token : Nat) (error : IO.Error) (failedAt : world)
  | acquire (mutex task : Nat)
  | release (mutex task : Nat)
  | administrative

def Event.Bytes (event : Event world) (before after : Journals) : Prop :=
  match event with
  | .rawCommit operation _ result _ _ => Commit operation result before after
  | _ => after = before

/-- The chronological projection of an execution contains every individual
native event on the captured endpoints. It states no protocol alignment. -/
structure Boundary (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) where
  position : world → Nat
  journals : Nat → Journals
  events : Nat → Event world
  agrees : ∀ state, Journals.observe view clientEndpoint serverEndpoint state = journals (position state)
  bytes : ∀ index, (events index).Bytes (journals index) (journals (index + 1))
  raw_begin : ∀ {index α} {operation : RawOperation α} {token task calledAt},
    events index = .rawBegin operation token task calledAt → native.began operation token calledAt ∧ position calledAt = index
  raw_commit : ∀ {index α} {operation : RawOperation α} {token result before after},
    events index = .rawCommit operation token result before after →
      native.committed operation token result before after ∧ position before = index ∧ position after = index + 1
  raw_return : ∀ {index α} {operation : RawOperation α} {token result returnedAt},
    events index = .rawReturn operation token result returnedAt → native.returned operation token result returnedAt
  raw_begin_recorded : ∀ {α} {operation : RawOperation α} {token calledAt},
    native.began operation token calledAt →
      ∃ task, events (position calledAt) = .rawBegin operation token task calledAt
  raw_commit_recorded : ∀ {α} {operation : RawOperation α} {token result before after},
    native.committed operation token result before after →
      events (position before) = .rawCommit operation token result before after
  raw_return_recorded : ∀ {α} {operation : RawOperation α} {token result returnedAt},
    native.returned operation token result returnedAt →
      events (position returnedAt) = .rawReturn operation token result returnedAt
  auxiliary_begin : ∀ {index α} {side : Side} {action : IO α} {token task calledAt},
    events index = .auxiliaryBegin side action token task calledAt →
      AuxiliaryPrimitive action ∧ auxiliary.began side action token calledAt ∧ position calledAt = index
  auxiliary_commit : ∀ {index α} {side : Side} {action : IO α} {token result before after},
    events index = .auxiliaryCommit side action token result before after →
      AuxiliaryPrimitive action ∧ auxiliary.committed side action token result before after ∧
        position before = index ∧ position after = index + 1
  auxiliary_return : ∀ {index α} {side : Side} {action : IO α} {token result returnedAt},
    events index = .auxiliaryReturn side action token result returnedAt → auxiliary.returned side action token result returnedAt
  auxiliary_begin_recorded : ∀ {α} {side : Side} {action : IO α} {token calledAt},
    AuxiliaryPrimitive action → auxiliary.began side action token calledAt →
      ∃ task, events (position calledAt) = .auxiliaryBegin side action token task calledAt
  auxiliary_commit_recorded : ∀ {α} {side : Side} {action : IO α} {token result before after},
    AuxiliaryPrimitive action → auxiliary.committed side action token result before after →
      events (position before) = .auxiliaryCommit side action token result before after
  auxiliary_return_recorded : ∀ {α} {side : Side} {action : IO α} {token result returnedAt},
    AuxiliaryPrimitive action → auxiliary.returned side action token result returnedAt →
      events (position returnedAt) = .auxiliaryReturn side action token result returnedAt
  completed_ordered : ∀ {α side} {action : IO α} {before after result},
    (io side).execute action before result after → position before ≤ position after
  during_ordered : ∀ {before after}, native.during before after → position before ≤ position after

theorem commit_monotone (operation : RawOperation α) (result : α) (before after : Journals)
    (committed : Commit operation result before after) (side : Side) :
    (before.sent side).IsPrefix (after.sent side) ∧ (before.received side).IsPrefix (after.received side) := by
  cases operation with
  | read owner descriptor maximum =>
    cases result with
    | error error => subst after; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | ok bytes =>
      obtain ⟨_, _, rfl⟩ := committed
      cases owner <;> cases side <;>
        simp only [Journals.appendReceived, Journals.sent, Journals.received, List.prefix_rfl, List.prefix_append, and_self]
  | write owner descriptor bytes offset count =>
    cases result with
    | error error => subst after; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | ok written =>
      obtain ⟨_, _, rfl⟩ := committed
      cases owner <;> cases side <;>
        simp only [Journals.appendSent, Journals.sent, Journals.received, List.prefix_rfl, List.prefix_append, and_self]

theorem Event.Bytes.monotone (event : Event world) (before after : Journals) (observed : event.Bytes before after)
    (side : Side) : (before.sent side).IsPrefix (after.sent side) ∧ (before.received side).IsPrefix (after.received side) := by
  cases event with
  | rawCommit operation token result first last => exact commit_monotone operation result before after observed side
  | _ => subst after; exact ⟨List.prefix_rfl, List.prefix_rfl⟩

theorem Event.Bytes.fifo (event : Event world) (before after : Journals) (observed : event.Bytes before after)
    (fifo : before.Fifo) : after.Fifo := by
  cases event with
  | rawCommit operation token result first last => exact commit_preserves_fifo operation result before after fifo observed
  | _ => exact observed ▸ fifo

theorem Boundary.monotone (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (first last : Nat) (ordered : first ≤ last) (side : Side) :
    ((timeline.journals first).sent side).IsPrefix ((timeline.journals last).sent side) ∧
      ((timeline.journals first).received side).IsPrefix ((timeline.journals last).received side) := by
  induction ordered with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | @step last bounded ih =>
    have next := (timeline.bytes last).monotone (timeline.events last) _ _ side
    exact ⟨ih.1.trans next.1, ih.2.trans next.2⟩

theorem Boundary.fifo (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (first last : Nat) (ordered : first ≤ last) (fresh : (timeline.journals first).Fifo) :
    (timeline.journals last).Fifo := by
  induction ordered with
  | refl => exact fresh
  | @step last bounded ih => exact (timeline.bytes last).fifo (timeline.events last) _ _ ih

theorem Boundary.world_monotone (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (before after : world) (ordered : timeline.position before ≤ timeline.position after) (side : Side) :
    ((Journals.observe view clientEndpoint serverEndpoint before).sent side).IsPrefix
        ((Journals.observe view clientEndpoint serverEndpoint after).sent side) ∧
      ((Journals.observe view clientEndpoint serverEndpoint before).received side).IsPrefix
        ((Journals.observe view clientEndpoint serverEndpoint after).received side) := by
  rw [timeline.agrees before, timeline.agrees after]
  exact timeline.monotone io view process clientEndpoint serverEndpoint native auxiliary _ _ ordered side

theorem Event.Bytes.outgoing_origin (event : Event world) (before after : Journals)
    (observed : event.Bytes before after) (side : Side) (changed : after.sent side ≠ before.sent side) :
    ∃ descriptor payload offset count token written first last,
      event = .rawCommit (.write side descriptor payload offset count) token (.ok written) first last := by
  cases event with
  | rawCommit operation token result first last =>
    cases operation with
    | read owner descriptor maximum =>
      cases result with
      | error error => exact False.elim (changed (observed ▸ rfl))
      | ok bytes =>
        obtain ⟨_, _, rfl⟩ := observed
        cases owner <;> cases side <;> exact False.elim (changed rfl)
    | write owner descriptor bytes offset count =>
      cases result with
      | error error => exact False.elim (changed (observed ▸ rfl))
      | ok written =>
        obtain ⟨_, _, rfl⟩ := observed
        cases owner <;> cases side
        · exact ⟨descriptor, bytes, offset, count, token, written, first, last, rfl⟩
        · exact False.elim (changed rfl)
        · exact False.elim (changed rfl)
        · exact ⟨descriptor, bytes, offset, count, token, written, first, last, rfl⟩
  | _ => exact False.elim (changed (observed ▸ rfl))

/-- Any outgoing bytes visible at a cut have a last individual successful
native write in that chronological prefix, including writes not yet returned. -/
theorem Boundary.last_outgoing_commit (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (first last : Nat) (ordered : first ≤ last) (side : Side)
    (changed : (timeline.journals last).sent side ≠ (timeline.journals first).sent side) :
    ∃ index descriptor payload offset count token written before after,
      first ≤ index ∧ index < last ∧
      timeline.events index = .rawCommit (.write side descriptor payload offset count) token (.ok written) before after ∧
      native.committed (.write side descriptor payload offset count) token (.ok written) before after ∧
      timeline.position before = index ∧ timeline.position after = index + 1 ∧
      (timeline.journals last).sent side = (timeline.journals (index + 1)).sent side := by
  induction ordered with
  | refl => exact False.elim (changed rfl)
  | @step current bounded ih =>
    by_cases quiet : (timeline.journals (current + 1)).sent side = (timeline.journals current).sent side
    · obtain ⟨index, descriptor, payload, offset, count, token, written, before, after,
        firstBound, lastBound, event, committed, atBefore, atAfter, output⟩ := ih (fun same => changed (quiet.trans same))
      exact ⟨index, descriptor, payload, offset, count, token, written, before, after,
        firstBound, by omega, event, committed, atBefore, atAfter, quiet.trans output⟩
    · obtain ⟨descriptor, payload, offset, count, token, written, before, after, event⟩ :=
        (timeline.bytes current).outgoing_origin (timeline.events current) _ _ side quiet
      obtain ⟨committed, atBefore, atAfter⟩ := timeline.raw_commit event
      exact ⟨current, descriptor, payload, offset, count, token, written, before, after,
        bounded, by omega, event, committed, atBefore, atAfter, rfl⟩

end Process.SessionChronology
