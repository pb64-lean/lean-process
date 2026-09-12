module

public import Process.SessionNativeEntry
public import Process.SessionServerCursor
public import Process.MachineJournalSource
public import Process.InvocationLoopSource
public import Process.SessionTreeOrigins
import all Process.SessionServerCursor
import all Process.InvocationTreeSource
import all Process.Effect
import all Process.SourceEntry
import all Process.SupervisorSource
import all Process.SessionScript
import all ProcessGuard.Supervisor

public section

noncomputable section

namespace Process.SessionServerStack

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex
open Process.SessionNativeEntry Process.SessionScript Process.SupervisorSource

private def ControlEndpointUse : SessionServerCursor.Operation α → Prop
  | .consume _ => True
  | _ => False

def CapturedUses (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) : Prop :=
  ∀ {α β} {operation : SessionServerCursor.Operation α} {target : RawOperation β}
    {token before calledAt}, target.side = .server → native.began target token calledAt →
    entry.calls (SessionServerCursor.invoke operation) target token before calledAt → ControlEndpointUse operation

/-- Captured control-endpoint calls belong to the actual persistent supervisor
root and its receive call sites. The scope specifies source use, not effects,
protocol state, or the number of messages. -/
structure SourceScope (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) (initial : SupervisorState) (started : world) where
  journal : MachineJournalSource.Journal (io .server) superviseMachine superviseInvoke initial started
  position : world → Nat
  positions : MachineJournalSource.CallPositions (Target := RawOperation) (io .server)
    superviseMachine superviseInvoke initial started journal (@entry.calls) position
  tree : InvocationTreeSource.Boundary (io .server) RawOperation
  loops : InvocationLoopSource.Boundary (io .server) tree
  activations : MachineJournalSource.Activations (io .server) superviseMachine superviseInvoke initial started
    journal (@entry.calls) position positions tree
  treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
    tree.entered (α := α) invocation action target token before calledAt →
      entry.calls action target token before calledAt
  root : ∀ {α} {operation : RawOperation α} {token calledAt}, operation.side = .server →
    native.began operation token calledAt →
      entry.calls (superviseMachine.interpret superviseInvoke initial) operation token started calledAt
  uses : CapturedUses io view process clientEndpoint serverEndpoint native entry

structure Receiver (io : MonadSemantics IO world) (initial : SupervisorState) (started : world)
    (operation : RawOperation α) (calledAt : world) where
  current : SupervisorState
  enteredAt : world
  history : HasInputHistory io (inputView initial) (inputView current) started enteredAt
  source : SessionOrigins.RawInvokes io
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩)
    operation enteredAt calledAt

structure JournalReceiver (io : MonadSemantics IO world) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (index : Nat) (operation : RawOperation α) (calledAt : world) where
  current : SupervisorState
  enteredAt : world
  consumed : SessionServerCursor.ConsumeInvocation io (journal.entry index).state current
    (journal.entry index).before enteredAt
  source : SessionOrigins.RawInvokes io
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩)
    operation enteredAt calledAt

def ConsumeAncestry (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io RawOperation)
    (iteration current : SupervisorState) (activation invocation : Nat) (before enteredAt : world) : Prop :=
  ∃ (trace : List (Event SessionServerCursor.Operation)) (leaf : Nat),
    InvocationTreeSource.Path io tree SessionServerCursor.invoke (SessionServerCursor.program iteration)
      (tree.left activation) before trace (.consume current) leaf enteredAt ∧ invocation = tree.left leaf

structure TreeJournalReceiver (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (index activation : Nat) (operation : RawOperation α) (token : Nat) (calledAt : world)
    extends JournalReceiver io initial started journal index operation calledAt where
  invocation : Nat
  entered : tree.entered invocation
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    operation token enteredAt calledAt
  ancestry : ConsumeAncestry io tree (journal.entry index).state current activation invocation
    (journal.entry index).before enteredAt

theorem native_call_has_tree_receiver (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt) :
    scope.positions.index token ≤ scope.journal.count ∧
      Nonempty (TreeJournalReceiver (io .server) scope.tree initial started scope.journal
        (scope.positions.index token) (scope.activations.invocation (scope.positions.index token)) operation token calledAt) := by
  have root := scope.root owner began
  have bounded := (scope.positions.entered root).1
  have entered := scope.activations.entered root
  simp only [superviseMachine, Program.interpret, Program.interpretFrom, superviseInvoke] at entered
  rcases scope.tree.bind_entered entered with stepEntered | ⟨_, _, _, impossible⟩
  · rw [← SessionServerCursor.source_is_supervise_step, SessionServerCursor.SourceStep,
      SessionServerCursor.interpreter_is_generic] at stepEntered
    obtain ⟨β, selected, trace, leaf, enteredAt, path, child⟩ :=
      InvocationTreeSource.bare_entered_has_path (io .server) scope.tree SessionServerCursor.invoke _ _ _ calledAt
        operation token stepEntered
    have use := scope.uses owner began (scope.treeCalls child)
    cases selected with
    | consume current =>
      change scope.tree.entered leaf (consumeControl current) operation token enteredAt calledAt at child
      rcases scope.tree.bind_entered child with receiving | ⟨_, _, _, impossible⟩
      · rw [← receive_source] at receiving
        obtain ⟨invoked, observed⟩ := path.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _ _
        have raw := SessionTreeOrigins.entered_has_raw_origin (io .server) scope.tree scope.loops .server entry
          scope.treeCalls _ (SessionInterleaving.receive_only _ _) (scope.tree.left leaf) operation token enteredAt calledAt receiving
        exact ⟨bounded, ⟨{
          current, enteredAt,
          consumed := ⟨trace, SessionOrigins.invokes_where _ _ _ _ invoked rfl, observed⟩,
          source := raw, invocation := scope.tree.left leaf, entered := receiving,
          ancestry := ⟨trace, leaf, path, rfl⟩ }⟩⟩
      · exact False.elim (scope.tree.pure_never impossible)
    | _ => cases use
  · exact False.elim (scope.tree.pure_never impossible)

private theorem consume_returned_continues (iteration current following : SupervisorState)
    (earlier later : List (Event SessionServerCursor.Operation)) (value : ConsumeResult)
    (invoked : Invokes (SessionServerCursor.program iteration) earlier (.consume current))
    (executed : Executes (SessionServerCursor.program iteration)
      (earlier ++ ⟨_, .consume current, value⟩ :: later) (.inr following)) :
    value = .consumed following ∧ later = [] := by
  have selected := SessionOrigins.invokes_where _ _ _ (SessionServerCursor.Consumes current) invoked rfl
  obtain ⟨signal, reaped, timeout, deadline, events, rfl⟩ :=
    SessionServerCursor.consume_invocation_trace iteration current earlier selected
  simp only [SessionServerCursor.program, List.cons_append, List.nil_append] at executed
  cases executed with
  | call executed =>
    dsimp only at executed
    split at executed
    · cases executed
    · cases executed with
      | call executed =>
        dsimp only at executed
        cases executed with
        | call executed =>
          dsimp only at executed
          cases executed with
          | call executed =>
            dsimp only at executed
            cases executed with
            | call executed =>
              dsimp only at executed
              split at executed
              · split at executed <;> cases executed
              · split at executed
                · cases executed
                · split at executed
                  · cases executed with
                    | call executed =>
                      cases value with
                      | fatal state => cases executed
                      | consumed state =>
                        dsimp only at executed
                        split at executed
                        · cases executed
                        · cases executed; exact ⟨rfl, rfl⟩
                      | eof state =>
                        cases executed with
                        | call executed =>
                          rename_i answer
                          cases answer with
                          | error error => cases executed
                          | ok answer => cases answer <;> cases executed
                  · cases executed

structure CompletedReceiver (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (iteration following : SupervisorState) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world) where
  current : SupervisorState
  enteredAt : world
  consumed : SessionServerCursor.ConsumeInvocation io iteration current before enteredAt
  receiveInvocation : Nat
  next : ControlEffects.Receive.State current.daemonPid
  received : CustodyEffects.Checked (ControlEffects.Receive.program current.controlFd
    ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩)
  returned : tree.returned receiveInvocation
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    enteredAt received after
  entered : tree.entered receiveInvocation
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    operation token enteredAt calledAt
  continued : received.val = .consumed next
  nextInput : inputView following = ⟨current.daemonPid, current.controlFd, next⟩

theorem completed_native_call_has_receiver (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt)
    (completed : scope.positions.index token < scope.journal.count) :
    Nonempty (CompletedReceiver (io .server) scope.tree
      (scope.journal.entry (scope.positions.index token)).state
      (scope.journal.entry (scope.positions.index token + 1)).state
      (scope.journal.entry (scope.positions.index token)).before
      (scope.journal.entry (scope.positions.index token + 1)).before operation token calledAt) := by
  have rootReturned := scope.activations.returned _ completed
  have rootEntered := scope.activations.entered (scope.root owner began)
  obtain ⟨middle, value, stepReturned, projected⟩ := scope.tree.bind_returned rootReturned
  obtain ⟨same, unchanged⟩ := (io .server).pure_inv (scope.tree.observed projected)
  have sameValue : value = .inr (scope.journal.entry (scope.positions.index token + 1)).state := by
    exact (congrArg Subtype.val same).symm.trans (scope.journal.returned _ completed).continued
  cases unchanged
  rcases scope.tree.bind_entered rootEntered with stepEntered | ⟨_, _, _, impossible⟩
  ·
      rw [sameValue] at stepReturned
      let leaf := scope.tree.left (scope.activations.invocation (scope.positions.index token))
      change scope.tree.returned leaf (superviseStep _) _ _ _ at stepReturned
      change scope.tree.entered leaf (superviseStep _) _ _ _ _ at stepEntered
      rw [← SessionServerCursor.source_is_supervise_step, SessionServerCursor.SourceStep,
        SessionServerCursor.interpreter_is_generic] at stepReturned stepEntered
      obtain ⟨sourceTrace, sourceRun⟩ := InvocationTreeSource.bare_returned_has_run (io .server) scope.tree
        SessionServerCursor.invoke _ leaf _ _ _ stepReturned
      have sourceExecuted := (sourceRun.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _).1
      obtain ⟨δ, selected, value, child, earlier, later, selectedAt, returnedAt, exactTrace, invoked, observed,
        returned, entered, suffix⟩ := sourceRun.locate_bare (io .server) scope.tree SessionServerCursor.invoke
          _ _ _ _ _ _ _ operation token stepEntered
      have use := scope.uses owner began (scope.treeCalls entered)
      cases selected with
      | consume current =>
        rw [exactTrace] at sourceExecuted
        obtain ⟨rfl, rfl⟩ := consume_returned_continues _ current _ earlier later value invoked sourceExecuted
        cases suffix
        have consumed : SessionServerCursor.ConsumeInvocation (io .server) _ current _ selectedAt :=
          ⟨earlier, SessionOrigins.invokes_where _ _ _ _ invoked rfl, observed⟩
        change scope.tree.returned child (consumeControl current) _ _ _ at returned
        change scope.tree.entered child (consumeControl current) _ _ _ _ at entered
        obtain ⟨receivedAt, received, receivedTree, projected⟩ := scope.tree.bind_returned returned
        obtain ⟨same, unchanged⟩ := (io .server).pure_inv (scope.tree.observed projected)
        cases unchanged
        rcases scope.tree.bind_entered entered with receiving | ⟨middle, other, ran, impossible⟩
        · rw [← receive_source] at receivedTree receiving
          split at same
          · rename_i outcome next nextReturned
            have nextEq := ConsumeResult.consumed.inj same
            refine ⟨⟨current, selectedAt, consumed, scope.tree.left child, next, received,
              receivedTree, receiving, nextReturned, ?_⟩⟩
            simpa only [inputView] using congrArg inputView nextEq
          · cases same
          · cases same
        · exact False.elim (scope.tree.pure_never impossible)
      | _ => cases use
  · exact False.elim (scope.tree.pure_never impossible)

/-- Generic loop and bind entry laws recover the actual receive activation and
all previous source inputs for a captured native call. -/
theorem native_call_has_journal_receiver (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt) :
    scope.positions.index token ≤ scope.journal.count ∧
      Nonempty (JournalReceiver (io .server) initial started scope.journal (scope.positions.index token) operation calledAt) := by
  obtain ⟨bounded, ⟨receiver⟩⟩ := native_call_has_tree_receiver io view process clientEndpoint serverEndpoint
    native entry initial started scope operation token calledAt owner began
  exact ⟨bounded, ⟨receiver.toJournalReceiver⟩⟩

theorem native_call_has_receiver (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt) :
    Nonempty (Receiver (io .server) initial started operation calledAt) := by
  obtain ⟨bounded, ⟨receiver⟩⟩ := native_call_has_journal_receiver io view process clientEndpoint serverEndpoint
    native entry initial started scope operation token calledAt owner began
  obtain ⟨trace, reached, observed⟩ := scope.journal.prefix (io .server) superviseMachine superviseInvoke initial started
    (scope.positions.index token) bounded
  have invoked : superviseMachine.Invokes initial trace (.step (scope.journal.entry (scope.positions.index token)).state) := by
    simpa only [List.append_nil] using reached.invokes (.here : Invokes
      (superviseMachine.step (scope.journal.entry (scope.positions.index token)).state) []
      (.step (scope.journal.entry (scope.positions.index token)).state))
  have history := SessionServerCursor.loop_receive_has_input_history (io .server) initial _ receiver.current started
    _ receiver.enteredAt trace invoked observed receiver.consumed
  exact ⟨⟨receiver.current, receiver.enteredAt, history, receiver.source⟩⟩

theorem Receiver.fixed_origin (io : MonadSemantics IO world) (initial : SupervisorState) (started : world)
    (operation : RawOperation α) (calledAt : world) (receiver : Receiver io initial started operation calledAt) :
    ∃ (state : ControlEffects.Receive.State initial.daemonPid) (enteredAt : world),
      ChannelEpoch.InputHistory io initial.controlFd (Ambient io)
        ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩ started state enteredAt ∧
      SessionOrigins.RawInvokes io (receiveScript initial.controlFd state) operation enteredAt calledAt := by
  obtain ⟨state, same, history⟩ := receiver.history
  have source := receiver.source
  change SessionOrigins.RawInvokes io
    (receiveScript (inputView receiver.current).2.1 (inputView receiver.current).2.2) operation receiver.enteredAt calledAt at source
  rw [same] at source
  exact ⟨state, receiver.enteredAt, history, source⟩

theorem journal_input_history (io : MonadSemantics IO world) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (first last : Nat) (ordered : first ≤ last) (bounded : last ≤ journal.count) :
    HasInputHistory io (inputView (journal.entry first).state) (inputView (journal.entry last).state)
      (journal.entry first).before (journal.entry last).before := by
  obtain ⟨trace, reached, observed⟩ := MachineJournalSource.Iterations.source_prefix io superviseMachine superviseInvoke _ _
    (journal.segment io superviseMachine superviseInvoke initial started first last ordered bounded)
  have invoked : superviseMachine.Invokes (journal.entry first).state trace (.step (journal.entry last).state) := by
    simpa only [List.append_nil] using reached.invokes
      (.here : Invokes (superviseMachine.step (journal.entry last).state) [] (.step (journal.entry last).state))
  exact loop_invocation_has_input_history io (journal.entry first).state (journal.entry last).state
    (journal.entry first).before (journal.entry last).before trace invoked observed

theorem JournalReceiver.history_from_index (io : MonadSemantics IO world) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (first index : Nat) (ordered : first ≤ index) (bounded : index ≤ journal.count)
    (operation : RawOperation α) (calledAt : world)
    (receiver : JournalReceiver io initial started journal index operation calledAt) :
    HasInputHistory io (inputView (journal.entry first).state) (inputView receiver.current)
      (journal.entry first).before receiver.enteredAt := by
  obtain ⟨trace, reached, observed⟩ := MachineJournalSource.Iterations.source_prefix io superviseMachine superviseInvoke _ _
    (journal.segment io superviseMachine superviseInvoke initial started first index ordered bounded)
  have invoked : superviseMachine.Invokes (journal.entry first).state trace (.step (journal.entry index).state) := by
    simpa only [List.append_nil] using reached.invokes
      (.here : Invokes (superviseMachine.step (journal.entry index).state) [] (.step (journal.entry index).state))
  exact SessionServerCursor.loop_receive_has_input_history io (journal.entry first).state (journal.entry index).state
    receiver.current (journal.entry first).before (journal.entry index).before receiver.enteredAt trace invoked observed receiver.consumed

theorem CompletedReceiver.root_history (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (index : Nat) (bounded : index ≤ journal.count)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (receiver : CompletedReceiver io tree (journal.entry index).state (journal.entry (index + 1)).state
      (journal.entry index).before (journal.entry (index + 1)).before operation token calledAt) :
    HasInputHistory io (inputView initial) (inputView receiver.current) started receiver.enteredAt := by
  obtain ⟨trace, reached, observed⟩ := journal.prefix io superviseMachine superviseInvoke initial started index bounded
  have invoked : superviseMachine.Invokes initial trace (.step (journal.entry index).state) := by
    simpa only [List.append_nil] using reached.invokes
      (.here : Invokes (superviseMachine.step (journal.entry index).state) [] (.step (journal.entry index).state))
  exact SessionServerCursor.loop_receive_has_input_history io initial (journal.entry index).state receiver.current
    started (journal.entry index).before receiver.enteredAt trace invoked observed receiver.consumed

theorem CompletedReceiver.history_to_receiver (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (initial : SupervisorState) (started : world)
    (journal : MachineJournalSource.Journal io superviseMachine superviseInvoke initial started)
    (first last : Nat) (ordered : first + 1 ≤ last) (bounded : last ≤ journal.count)
    (firstOp : RawOperation α) (firstToken : Nat) (firstAt : world)
    (previous : CompletedReceiver io tree (journal.entry first).state (journal.entry (first + 1)).state
      (journal.entry first).before (journal.entry (first + 1)).before firstOp firstToken firstAt)
    (lastOp : RawOperation β) (lastAt : world)
    (current : JournalReceiver io initial started journal last lastOp lastAt) :
    HasInputHistory io ⟨previous.current.daemonPid, previous.current.controlFd, previous.next⟩
      (inputView current.current) (journal.entry (first + 1)).before current.enteredAt := by
  have history := current.history_from_index io initial started journal (first + 1) last ordered bounded lastOp lastAt
  rw [previous.nextInput] at history
  exact history

end Process.SessionServerStack

end
