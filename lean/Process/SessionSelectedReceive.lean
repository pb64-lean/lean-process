module

public import Process.SessionServerStack
import all Process.SessionServerStack
import all Process.InvocationTreeSource
import all Process.SessionServerCursor
import all Process.SessionScript
import all ProcessGuard.Supervisor

public section

namespace Process.SessionSelectedReceive

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript Process.SupervisorSource

/-- A selected receive activation returns with the completed supervisor step
that contains its source path. -/
theorem chosen_receive_returns (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (completed : scope.positions.index token < scope.journal.count)
    (receiver : SessionServerStack.JournalReceiver (io .server) initial started scope.journal
      (scope.positions.index token) operation calledAt)
    (invocation : Nat)
    (ancestry : SessionServerStack.ConsumeAncestry (io .server) scope.tree
      (scope.journal.entry (scope.positions.index token)).state receiver.current
      (scope.activations.invocation (scope.positions.index token)) invocation
      (scope.journal.entry (scope.positions.index token)).before receiver.enteredAt) :
    ∃ (received : CustodyEffects.Checked (ControlEffects.Receive.program receiver.current.controlFd
        ⟨⟨receiver.current.heartbeat, receiver.current.registrations⟩, receiver.current.framer⟩))
      (next : ControlEffects.Receive.State receiver.current.daemonPid),
      scope.tree.returned invocation
        (receiveScript receiver.current.controlFd
          ⟨⟨receiver.current.heartbeat, receiver.current.registrations⟩, receiver.current.framer⟩).interpret
        receiver.enteredAt received (scope.journal.entry (scope.positions.index token + 1)).before ∧
      received.val = .consumed next ∧
      inputView (scope.journal.entry (scope.positions.index token + 1)).state =
        ⟨receiver.current.daemonPid, receiver.current.controlFd, next⟩ := by
  have rootReturned := scope.activations.returned _ completed
  obtain ⟨middle, value, stepReturned, projected⟩ := scope.tree.bind_returned rootReturned
  obtain ⟨same, unchanged⟩ := (io .server).pure_inv (scope.tree.observed projected)
  have sameValue : value = .inr (scope.journal.entry (scope.positions.index token + 1)).state :=
    (congrArg Subtype.val same).symm.trans (scope.journal.returned _ completed).continued
  cases unchanged
  rw [sameValue] at stepReturned
  change scope.tree.returned (scope.tree.left (scope.activations.invocation (scope.positions.index token)))
    (superviseStep _) _ _ _ at stepReturned
  rw [← SessionServerCursor.source_is_supervise_step, SessionServerCursor.SourceStep,
    SessionServerCursor.interpreter_is_generic] at stepReturned
  obtain ⟨trace, run⟩ := InvocationTreeSource.bare_returned_has_run (io .server) scope.tree
    SessionServerCursor.invoke _ _ _ _ _ stepReturned
  obtain ⟨earlier, leaf, path, sameInvocation⟩ := ancestry
  obtain ⟨value, returnedAt, later, exactTrace, returned, suffix⟩ := path.returned_in_run (io .server) scope.tree
    SessionServerCursor.invoke _ _ _ _ _ _ _ trace _ _ run
  have executed := (run.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _).1
  rw [exactTrace] at executed
  have invoked := (path.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _ _).1
  obtain ⟨rfl, rfl⟩ := SessionServerStack.consume_returned_continues _ receiver.current _ earlier later value invoked executed
  cases suffix
  change scope.tree.returned leaf (consumeControl receiver.current) _ _ _ at returned
  obtain ⟨receivedAt, received, receivedTree, projected⟩ := scope.tree.bind_returned returned
  obtain ⟨same, unchanged⟩ := (io .server).pure_inv (scope.tree.observed projected)
  cases unchanged
  rw [← receive_source, ← sameInvocation] at receivedTree
  split at same
  · rename_i outcome next nextReturned
    have nextEq := ConsumeResult.consumed.inj same
    exact ⟨received, next, receivedTree, nextReturned, by
      simpa only [inputView] using congrArg inputView nextEq⟩
  · cases same
  · cases same

end Process.SessionSelectedReceive
