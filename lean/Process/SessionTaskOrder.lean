module

public import Process.SessionChronology
public import Process.SessionSource
import all Process.SessionChronology
import all Process.SessionDuplex

public section

namespace Process.SessionTaskOrder

open Process.Effect Process.SessionDuplex Process.SessionInterleaving Process.SessionSource
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

/-- Native task and mutex scope. An active blocking call belongs to one task;
an atomic child's task retains its mutex until that child leaves its call stack. -/
structure NativeTasks (cell world : Type) (io : Side → MonadSemantics IO world)
    (view : DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (position : world → Nat) where
  task : Nat → Nat
  active : Nat → Nat → Nat → Prop
  held : Std.Mutex cell → Nat → Nat → Prop
  atomicChild : {α β : Type} → Std.Mutex cell → Std.AtomicT cell IO α → RawOperation β → Nat → world → world → Prop
  atomic_held : ∀ {α β : Type} {mutex : Std.Mutex cell} {action : Std.AtomicT cell IO α}
      {operation : RawOperation β} {token root calledAt index},
    atomicChild mutex action operation token root calledAt → active (task token) token index → held mutex (task token) index
  exclusive : ∀ {mutex first second index}, held mutex first index → held mutex second index → first = second
  one_call : ∀ {task first second index}, active task first index → active task second index → first = second
  begin_unique : ∀ {α β} {operation : RawOperation α} {other : RawOperation β} {token first second},
    native.began operation token first → native.began other token second → position first = position second
  committed_active : ∀ {α} {operation : RawOperation α} {token result before after},
    native.committed operation token result before after → active (task token) token (position before)
  pending_active : ∀ {α} {operation : RawOperation α} {token calledAt result before after index},
    native.began operation token calledAt → native.committed operation token result before after →
      position calledAt ≤ index → index ≤ position before → active (task token) token index
  commit_unique : ∀ {α β} {operation : RawOperation α} {other : RawOperation β}
      {token firstResult secondResult firstBefore firstAfter secondBefore secondAfter},
    native.committed operation token firstResult firstBefore firstAfter →
    native.committed other token secondResult secondBefore secondAfter → position firstBefore = position secondBefore

/-- Endpoint access is confined to actual client critical-section sources and
the dedicated supervisor task. This scope contains no state or byte invariant. -/
structure SourceScope (io : Side → MonadSemantics IO world) (view : DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (position : world → Nat) (tasks : NativeTasks ProtocolState world io view process clientEndpoint serverEndpoint native position)
    (client : Client) (serverTask : Nat) : Prop where
  client : ∀ {α} {operation : RawOperation α} {token calledAt}, operation.side = .client →
    native.began operation token calledAt → client.ProtocolCell (fun mutex =>
      ∃ (β : Type) (action : ClientOperation client β) (root : world),
        tasks.atomicChild mutex action.invoke operation token root calledAt)
  server : ∀ {α} {operation : RawOperation α} {token calledAt}, operation.side = .server →
    native.began operation token calledAt → tasks.task token = serverTask

/-- A second call cannot commit on the same owned endpoint while its current
native call is pending: the client uses its actual mutex, the server one task. -/
theorem no_owner_commit_while_pending (io : Side → MonadSemantics IO world) (view : DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (position : world → Nat) (tasks : NativeTasks ProtocolState world io view process clientEndpoint serverEndpoint native position)
    (client : Client) (serverTask : Nat) (scope : SourceScope io view process clientEndpoint serverEndpoint native position tasks client serverTask)
    (operation : RawOperation α) (token : Nat) (calledAt : world) (result : α) (before after : world)
    (began : native.began operation token calledAt) (committed : native.committed operation token result before after)
    (other : RawOperation β) (otherToken : Nat) (otherResult : β) (otherBefore otherAfter : world)
    (otherCommit : native.committed other otherToken otherResult otherBefore otherAfter)
    (sameSide : other.side = operation.side)
    (lower : position calledAt ≤ position otherBefore) (upper : position otherBefore < position before) : False := by
  have active := tasks.pending_active began committed lower (Nat.le_of_lt upper)
  have otherActive := tasks.committed_active otherCommit
  obtain ⟨otherCalled, otherBegan, _⟩ := native.commit_origin otherCommit
  have sameTask : tasks.task token = tasks.task otherToken := by
    cases side : operation.side with
    | client =>
      have otherSide : other.side = .client := sameSide.trans side
      obtain ⟨α, action, root, parent⟩ := scope.client side began
      obtain ⟨β, otherAction, otherRoot, otherParent⟩ := scope.client otherSide otherBegan
      exact tasks.exclusive (tasks.atomic_held parent active) (tasks.atomic_held otherParent otherActive)
    | server =>
      exact (scope.server side began).trans (scope.server (sameSide.trans side) otherBegan).symm
  have sameToken := tasks.one_call active (sameTask ▸ otherActive)
  rw [← sameToken] at otherCommit
  have samePosition := tasks.commit_unique committed otherCommit
  omega

theorem Event.Bytes.sent_unchanged (event : SessionChronology.Event world) (before after : Journals)
    (observed : event.Bytes before after) (side : Side)
    (absent : ∀ {α} (operation : RawOperation α) token result first last,
      event = .rawCommit operation token result first last → operation.side ≠ side) :
    after.sent side = before.sent side := by
  cases event with
  | rawCommit operation token result first last =>
    have different := absent operation token result first last rfl
    cases owner : operation.side <;> cases side
    · exact False.elim (different owner)
    · exact commit_peer_sent .client operation result before after owner observed
    · exact commit_peer_sent .server operation result before after owner observed
    · exact False.elim (different owner)
  | _ => exact observed ▸ rfl

theorem pending_call_preserves_outgoing (io : Side → MonadSemantics IO world) (view : DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (tasks : NativeTasks ProtocolState world io view process clientEndpoint serverEndpoint native timeline.position)
    (client : Client) (serverTask : Nat)
    (scope : SourceScope io view process clientEndpoint serverEndpoint native timeline.position tasks client serverTask)
    (operation : RawOperation α) (token : Nat) (calledAt : world) (result : α) (before after : world)
    (began : native.began operation token calledAt) (committed : native.committed operation token result before after) :
    (Journals.observe view clientEndpoint serverEndpoint before).sent operation.side =
      (Journals.observe view clientEndpoint serverEndpoint calledAt).sent operation.side := by
  obtain ⟨origin, original, during⟩ := native.commit_origin committed
  have ordered : timeline.position calledAt ≤ timeline.position before := by
    rw [tasks.begin_unique began original]
    exact timeline.during_ordered during
  suffices ∀ last, timeline.position calledAt ≤ last → last ≤ timeline.position before →
      (timeline.journals last).sent operation.side = (timeline.journals (timeline.position calledAt)).sent operation.side by
    rw [timeline.agrees before, timeline.agrees calledAt]
    exact this _ ordered (Nat.le_refl _)
  intro last lower upper
  induction lower with
  | refl => rfl
  | @step middle bounded ih =>
    have previous := ih (by omega)
    have quiet := Event.Bytes.sent_unchanged (timeline.events middle) _ _ (timeline.bytes middle) operation.side (by
      intro β other otherToken otherResult otherBefore otherAfter selected sameSide
      obtain ⟨otherCommit, atBefore, atAfter⟩ := timeline.raw_commit selected
      exact no_owner_commit_while_pending io view process clientEndpoint serverEndpoint native timeline.position tasks
        client serverTask scope operation token calledAt result before after began committed other otherToken otherResult
        otherBefore otherAfter otherCommit sameSide (by rw [atBefore]; exact bounded) (by rw [atBefore]; omega))
    exact quiet.trans previous

end Process.SessionTaskOrder
