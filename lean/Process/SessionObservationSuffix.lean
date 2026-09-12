module

public import Process.SessionSelectedReceive
public import Process.SessionRegistrationSource
import all Process.SessionSelectedReceive
import all Process.SessionServerStack
import all Process.SessionInitializedSource
import all Process.SessionTransportSource
import all Process.SupervisorSource
import all Process.SessionScript

public section

namespace Process.SessionObservationSuffix

open Process.Effect Process.Settlement ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript Process.SupervisorSource

private structure RawCompletion (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (first last : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid)
    (before returnedAt lastBefore : world) (invocation : Nat) where
  next : ControlEffects.Receive.State first.1
  checked : CustodyEffects.Checked (ControlEffects.Receive.program first.2.1 first.2.2)
  returned : tree.returned invocation (receiveScript first.2.1 first.2.2).interpret before checked returnedAt
  continued : checked.val = .consumed next
  following : HasInputHistory io ⟨first.1, first.2.1, next⟩ last returnedAt lastBefore

structure Completion (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (first last : ControlEffects.Receive.State daemonPid)
    (before returnedAt lastBefore : world) (invocation : Nat) where
  next : ControlEffects.Receive.State daemonPid
  checked : CustodyEffects.Checked (ControlEffects.Receive.program descriptor first)
  returned : tree.returned invocation (receiveScript descriptor first).interpret before checked returnedAt
  continued : checked.val = .consumed next
  following : ChannelEpoch.InputHistory io descriptor (Ambient io) next returnedAt last lastBefore

theorem ordered_observations_have_source_suffix (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (firstBefore firstAfter lastBefore lastAfter : ResourceState × Guard.Client.ProtocolState)
    (first : SessionRequestSource.Observation io client transport native firstBefore firstAfter)
    (last : SessionRequestSource.Observation io client transport native lastBefore lastAfter)
    (ordered : native.serverScope.positions.index first.token < native.serverScope.positions.index last.token) :
    Nonempty (Completion (io .server) native.serverScope.tree first.source.descriptor first.source.dispatch.state
      last.source.dispatch.state first.source.dispatch.before
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token + 1)).before
      last.source.dispatch.before first.receiveInvocation) := by
  have completed : native.serverScope.positions.index first.token < native.serverScope.journal.count :=
    Nat.lt_of_lt_of_le ordered last.bounded
  obtain ⟨checked, next, returned, continued, nextInput⟩ := SessionSelectedReceive.chosen_receive_returns io transport.view
    transport.process transport.clientEndpoint transport.serverEndpoint transport.linearization native.entry native.initial
    native.started native.serverScope first.operation first.token first.calledAt completed first.receiver first.receiveInvocation first.receiveAncestry
  let previous : SessionServerStack.CompletedReceiver (io .server) native.serverScope.tree
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token)).state
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token + 1)).state
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token)).before
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token + 1)).before
      first.operation first.token first.calledAt := {
    current := first.receiver.current, enteredAt := first.receiver.enteredAt, consumed := first.receiver.consumed,
    receiveInvocation := first.receiveInvocation, next, received := checked, returned,
    entered := first.receiveEntered, continued, nextInput }
  have following := previous.history_to_receiver (io .server) native.serverScope.tree native.initial native.started
    native.serverScope.journal (native.serverScope.positions.index first.token) (native.serverScope.positions.index last.token)
    (by omega) last.bounded first.operation first.token first.calledAt last.operation last.calledAt last.receiver
  have raw : Nonempty (RawCompletion (io .server) native.serverScope.tree (inputView first.receiver.current)
      (inputView last.receiver.current) first.receiver.enteredAt
      (native.serverScope.journal.entry (native.serverScope.positions.index first.token + 1)).before
      last.receiver.enteredAt first.receiveInvocation) := ⟨⟨next, checked, returned, continued, following⟩⟩
  rw [first.sourceView, last.sourceView, ← first.sourceBefore, ← last.sourceBefore] at raw
  obtain ⟨raw⟩ := raw
  obtain ⟨final, same, history⟩ := raw.following
  have sameState : last.source.dispatch.state = final := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj same).2)
  exact ⟨⟨raw.next, raw.checked, raw.returned, raw.continued, sameState ▸ history⟩⟩

end Process.SessionObservationSuffix
