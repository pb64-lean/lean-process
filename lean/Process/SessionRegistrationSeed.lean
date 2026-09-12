module

public import Process.SessionRegistrationCompletion
public import Process.SessionObservationOrder
public import Process.SessionObservationSuffix
public import Process.SessionObservedPosition
import all Process.SessionInitializedSource
import all Process.SessionChosenCompletion
import all Process.SessionScript
import all Process.SessionEpochStart

public section

namespace Process.SessionRegistrationSeed

open Process.Effect Process.Settlement ProcessGuard ProcessGuard.Posix Process.SessionDuplex

private theorem source_starts_epoch (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (context : SessionEpochStart.Context io daemonPid)
    (descriptor : Fd) (same : descriptor = context.descriptor)
    (state next : ControlEffects.Receive.State daemonPid) (before after calledAt : world)
    (operation : RawOperation α) (token : Nat)
    (source : SessionCompletedReceive.Frames io tree descriptor state next before after operation token calledAt)
    (frame : SessionCompletedFrames.Frame io tree descriptor (state.framer.feed source.bytes).frames
      state.control next.control source.readAt after operation token calledAt)
    (history : ChannelEpoch.InputHistory io descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state))
    (executed : io.execute (ControlEffects.Receive.run descriptor state) before received after)
    (continued : received.val = .consumed next) :
    ∃ (count : Nat), count ≤ context.client.length ∧
      ∃ anchor : SessionEpochStart.Anchor context next after count,
        anchor.initial = next ∧ anchor.started = after ∧
        ChannelEpoch.InputHistory io context.descriptor context.quiet next after anchor.initial anchor.started := by
  subst descriptor
  obtain ⟨count, bounded, _, _, anchor, state, world, following⟩ := SessionCompletedAnchor.completed_receive_starts_epoch
    io tree context state next before after operation token calledAt source frame history bounded received executed continued
  exact ⟨count + 1, bounded, anchor, state, world, following⟩

structure Seed (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (token : RegistrationToken) (identity lease : Nat)
    (before after : ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after) where
  admission : CachedReleaseSource.Admission transport.names token identity lease native.initial.daemonPid
  initial : ControlEffects.Receive.State native.initial.daemonPid
  started : ResourceState
  count : Nat
  bounded : count ≤ observed.context.client.length
  anchor : SessionEpochStart.Anchor observed.context initial started count
  origin : ChannelEpoch.InputHistory (io .server) observed.context.descriptor observed.context.quiet
    admission.state admission.atState anchor.initial anchor.started
  suffix : ChannelEpoch.InputHistory (io .server) observed.context.descriptor observed.context.quiet
    initial started observed.source.dispatch.state observed.source.dispatch.before

/-- A successful use of a registered token supplies its original fixed-lease
admission and the intervening source history for the current request. -/
theorem registered_lookup_has_seed (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (registration : SessionRegistrationSource.Registration io client transport native group token identity started finished body)
    (before after : ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after)
    (entry : BoundProcessGroup)
    (lookup : observed.source.dispatch.current.registrations.findToken? token = some entry) :
    Nonempty (Seed io client transport native token identity registration.lease before after observed) := by
  have ordered := SessionObservationOrder.registered_before_lookup io client transport native group token identity started finished
    body registration before after observed entry lookup
  obtain ⟨returned⟩ := SessionObservationSuffix.ordered_observations_have_source_suffix io client transport native
    body.before body.after before after registration.observed observed ordered
  have actualReturn := returned.returned
  rw [SessionScript.receive_source] at actualReturn
  obtain ⟨completed⟩ := SessionChosenCompletion.observed_receive_completes io client transport native body.before body.after
    registration.observed returned.next _ returned.checked actualReturn returned.continued
  obtain ⟨admission, stateExact, worldExact, groupExact⟩ := SessionRegistrationCompletion.completed_registration_has_fixed_admission
    io client transport native group token identity started finished body registration returned.next _ completed
  have bounded := SessionObservedPosition.earlier_read_within_context io client transport native body.before body.after before after
    registration.observed observed ordered
  rw [← completed.readAt] at bounded
  have earlier : ChannelEpoch.InputHistory (io .server) registration.observed.source.descriptor (SupervisorSource.Ambient (io .server))
      ⟨⟨native.initial.heartbeat, native.initial.registrations⟩, native.initial.framer⟩ native.started
      registration.observed.source.initial registration.observed.source.started := by
    exact registration.observed.earlier
  have current : ChannelEpoch.InputHistory (io .server) registration.observed.source.descriptor (SupervisorSource.Ambient (io .server))
      registration.observed.source.initial registration.observed.source.started
      registration.observed.source.dispatch.state registration.observed.source.dispatch.before := by
    simpa only [registration.observed.quiet] using registration.observed.source.dispatch.history
  have history : ChannelEpoch.InputHistory (io .server) registration.observed.source.descriptor observed.context.quiet
      observed.context.initial observed.context.started registration.observed.source.dispatch.state registration.observed.source.dispatch.before := by
    simpa only [observed.contextQuiet, observed.contextInitial, observed.contextStarted] using
      ChannelEpoch.InputHistory.append (io .server) _ _ _ _ _ _ _ _ earlier current
  have descriptor : registration.observed.source.descriptor = observed.context.descriptor :=
    registration.observed.descriptor.trans observed.contextDescriptor.symm
  obtain ⟨count, countBound, anchor, anchorState, anchorWorld, following⟩ := source_starts_epoch
    (io .server) native.serverScope.tree observed.context registration.observed.source.descriptor descriptor
      registration.observed.source.dispatch.state returned.next registration.observed.source.dispatch.before _ registration.observed.calledAt
      registration.observed.operation registration.observed.token completed.source completed.frame history bounded returned.checked
      (native.serverScope.tree.observed actualReturn) returned.continued
  refine ⟨⟨admission, returned.next, _, count, countBound, anchor, ?_, ?_⟩⟩
  · simpa only [stateExact, worldExact] using following
  · simpa only [descriptor, observed.contextQuiet] using returned.following

end Process.SessionRegistrationSeed
