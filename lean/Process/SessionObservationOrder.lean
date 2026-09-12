module

public import Process.SessionRegistrationSource
public import Process.SessionJournalFrontier
public import Process.SessionIterationUnique
import all Process.SessionServerCursor
import all Process.SessionServerStack
import all Process.SupervisorSource
import all Process.SessionScript
import all Process.SessionInitializedSource
import all Process.SessionTransportSource
import all ProcessGuard.SupervisorInvariants

public section

namespace Process.SessionObservationOrder

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

theorem same_iteration_same_reply (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (context : SessionEpochStart.Context (io .server) initial.daemonPid)
    (descriptor : context.descriptor = initial.controlFd)
    (initialState : context.initial = ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩)
    (initialWorld : context.started = started) (quiet : context.quiet = SupervisorSource.Ambient (io .server))
    (firstFd lastFd : Fd) (firstBytes lastBytes : ByteArray) (firstOffset firstCount lastOffset lastCount : USize)
    (firstToken lastToken : Nat) (firstAt lastAt : world)
    (firstBegan : native.began (.write .server firstFd firstBytes firstOffset firstCount) firstToken firstAt)
    (lastBegan : native.began (.write .server lastFd lastBytes lastOffset lastCount) lastToken lastAt)
    (bounded : scope.positions.index firstToken ≤ scope.journal.count)
    (same : scope.positions.index firstToken = scope.positions.index lastToken)
    (firstOrdered : context.position firstAt ≤ context.last) (lastOrdered : context.position lastAt ≤ context.last) :
    Guard.Client.parseResponseBytes firstBytes = Guard.Client.parseResponseBytes lastBytes := by
  obtain ⟨shared⟩ := SessionIterationUnique.equal_iteration_shares_receive io view process clientEndpoint serverEndpoint
    native entry initial started scope (.write .server firstFd firstBytes firstOffset firstCount) firstToken firstAt
      (.write .server lastFd lastBytes lastOffset lastCount) lastToken lastAt rfl firstBegan rfl lastBegan same
  obtain ⟨trace, reached, observed⟩ := scope.journal.prefix (io .server) superviseMachine superviseInvoke initial started
    (scope.positions.index firstToken) bounded
  have invoked : superviseMachine.Invokes initial trace (.step (scope.journal.entry (scope.positions.index firstToken)).state) := by
    simpa only [List.append_nil] using reached.invokes (.here : Invokes
      (superviseMachine.step (scope.journal.entry (scope.positions.index firstToken)).state) []
      (.step (scope.journal.entry (scope.positions.index firstToken)).state))
  obtain ⟨state, input, history⟩ := SessionServerCursor.loop_receive_has_input_history (io .server) initial _ shared.current started
    _ shared.enteredAt trace invoked observed shared.consumed
  have firstEntered := shared.first
  have lastEntered := shared.last
  change scope.tree.entered shared.invocation
    (receiveScript (SupervisorSource.inputView shared.current).2.1 (SupervisorSource.inputView shared.current).2.2).interpret
    _ _ _ _ at firstEntered lastEntered
  rw [input] at firstEntered lastEntered
  dsimp only [SupervisorSource.inputView] at firstEntered lastEntered
  have history : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state shared.enteredAt := by
    simpa only [descriptor, initialState, initialWorld, quiet, SupervisorSource.inputView] using history
  rw [← descriptor] at firstEntered lastEntered
  obtain ⟨frames⟩ := SessionIterationUnique.receive_calls_share_frames (io .server) scope.tree entry scope.treeCalls context state
    shared.invocation shared.enteredAt history firstFd lastFd firstBytes lastBytes firstOffset firstCount lastOffset lastCount
      firstToken lastToken firstAt lastAt firstEntered lastEntered firstOrdered lastOrdered
  obtain ⟨frame⟩ := SessionIterationUnique.frames_calls_share_frame (io .server) scope.tree scope.loops context.descriptor
    (state.framer.feed frames.bytes).frames state.control frames.invocation frames.readAt _ firstToken firstAt _ lastToken lastAt
      frames.bounded frames.first frames.last
  obtain ⟨send⟩ := SessionIterationUnique.frame_calls_share_send (io .server) scope.tree entry scope.treeCalls context.descriptor
    state.control frame.bytes frame.invocation frames.readAt _ firstToken firstAt _ lastToken lastAt frame.first frame.last
  exact SessionIterationUnique.shared_send_payloads_parse (io .server) scope.tree scope.loops entry scope.treeCalls
    firstFd lastFd firstBytes lastBytes firstOffset firstCount lastOffset lastCount firstToken lastToken firstAt lastAt send

theorem observations_same_index_reply (io : Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (firstBefore firstAfter lastBefore lastAfter : Settlement.ResourceState × Guard.Client.ProtocolState)
    (first : SessionRequestSource.Observation io client transport native firstBefore firstAfter)
    (last : SessionRequestSource.Observation io client transport native lastBefore lastAfter)
    (same : native.serverScope.positions.index first.token = native.serverScope.positions.index last.token) :
    Guard.Client.parseResponseBytes first.source.writer.payload = Guard.Client.parseResponseBytes last.source.writer.payload := by
  have firstBegan := first.began
  have lastBegan := last.began
  rw [first.writeOperation] at firstBegan
  rw [last.writeOperation] at lastBegan
  have firstBound : first.context.position first.calledAt ≤ first.context.last := by
    calc
      _ = native.timeline.position first.calledAt := congrFun first.contextPosition _
      _ ≤ native.timeline.position firstAfter.1 := first.calledBeforeReturn
      _ = first.context.last := (congrFun first.contextPosition _).symm.trans first.atEnd
  have lastBound : last.context.position last.calledAt ≤ last.context.last := by
    calc
      _ = native.timeline.position last.calledAt := congrFun last.contextPosition _
      _ ≤ native.timeline.position lastAfter.1 := last.calledBeforeReturn
      _ = last.context.last := (congrFun last.contextPosition _).symm.trans last.atEnd
  rcases Nat.le_total (native.timeline.position first.calledAt) (native.timeline.position last.calledAt) with ordered | ordered
  · apply same_iteration_same_reply io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
      transport.linearization native.entry native.initial native.started native.serverScope last.context
      last.contextDescriptor last.contextInitial last.contextStarted last.contextQuiet
      first.source.descriptor last.source.descriptor first.source.writer.payload last.source.writer.payload
      (USize.ofNat first.source.writer.offset) (USize.ofNat first.source.writer.count)
      (USize.ofNat last.source.writer.offset) (USize.ofNat last.source.writer.count)
      first.token last.token first.calledAt last.calledAt firstBegan lastBegan first.bounded same ?_ lastBound
    rw [last.contextPosition] at lastBound ⊢
    exact Nat.le_trans ordered lastBound
  · apply same_iteration_same_reply io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
      transport.linearization native.entry native.initial native.started native.serverScope first.context
      first.contextDescriptor first.contextInitial first.contextStarted first.contextQuiet
      first.source.descriptor last.source.descriptor first.source.writer.payload last.source.writer.payload
      (USize.ofNat first.source.writer.offset) (USize.ofNat first.source.writer.count)
      (USize.ofNat last.source.writer.offset) (USize.ofNat last.source.writer.count)
      first.token last.token first.calledAt last.calledAt firstBegan lastBegan first.bounded same firstBound ?_
    rw [first.contextPosition] at firstBound ⊢
    exact Nat.le_trans ordered firstBound

private def frontier (view : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) : Nat :=
  view.2.2.control.registrations.nextRegistrationToken

theorem observation_frontier (io : Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (before after : Settlement.ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after)
    (current : observed.source.dispatch.current = observed.source.dispatch.state.control) :
    observed.source.dispatch.current.registrations.nextRegistrationToken =
      (native.serverScope.journal.entry (native.serverScope.positions.index observed.token)).state.registrations.nextRegistrationToken := by
  have received := congrArg frontier observed.sourceView
  have unchanged := congrArg frontier (SessionServerCursor.consume_invocation_preserves_input (io .server)
    _ _ _ _ observed.receiver.consumed).1
  rw [current]
  simpa only [frontier, SupervisorSource.inputView] using received.symm.trans unchanged

theorem registered_before_lookup (io : Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (started finished : Settlement.ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (registration : SessionRegistrationSource.Registration io client transport native group token identity started finished body)
    (before after : Settlement.ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after)
    (entry : BoundProcessGroup)
    (lookup : observed.source.dispatch.current.registrations.findToken? token = some entry) :
    native.serverScope.positions.index registration.observed.token < native.serverScope.positions.index observed.token := by
  apply Nat.lt_of_not_ge
  intro reverse
  have history := SessionServerStack.journal_input_history (io .server) native.initial native.started native.serverScope.journal
    (native.serverScope.positions.index observed.token) (native.serverScope.positions.index registration.observed.token)
      reverse registration.observed.bounded
  have advanced := SessionJournalFrontier.history_advances_frontier (io .server) _ _ _ _ history
  have observedFrontier := observation_frontier io client transport native before after observed observed.canonicalCurrent
  have registrationFrontier := observation_frontier io client transport native body.before body.after registration.observed registration.observed.canonicalCurrent
  have frontierOrder : observed.source.dispatch.current.registrations.nextRegistrationToken ≤
      registration.observed.source.dispatch.current.registrations.nextRegistrationToken := by
    rw [observedFrontier, registrationFrontier]
    simpa only [SupervisorSource.inputView] using advanced
  obtain ⟨trace, executed⟩ := registration.admission.returned.property
  rw [registration.admission.accepted] at executed
  obtain ⟨descriptor, registered, _⟩ := AdmissionEffects.register_success_acquires
    registration.observed.source.dispatch.current.registrations registration.admission.next group token trace executed
  exact SessionJournalFrontier.retained_token_cannot_be_new observed.source.dispatch.current.registrations
    registration.observed.source.dispatch.current.registrations registration.admission.next frontierOrder token entry lookup group descriptor registered

end Process.SessionObservationOrder
