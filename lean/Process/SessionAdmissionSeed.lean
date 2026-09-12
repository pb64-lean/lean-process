module

public import Process.SessionCompletedAnchor
public import Process.SessionCompletedRegistration
public import Process.GateAdmissionSource
import all Process.SessionEpochStart

public section

namespace Process.SessionAdmissionSeed

open Process.Effect Process.Settlement ProcessGuard ProcessGuard.Posix Process.SessionDuplex

structure Seed (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (context : SessionEpochStart.Context (io .server) daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (next : ControlEffects.Receive.State daemonPid) (after : ResourceState) where
  count : Nat
  present : count < context.client.length
  request : context.client[count].request = .register group
  lease : Nat
  admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid
  state : admission.state = next
  returnedAt : admission.atState = after
  groupIdentity : admission.original.processGroup = group
  anchor : SessionEpochStart.Anchor context next after (count + 1)
  emptyState : anchor.initial = admission.state
  emptyWorld : anchor.started = admission.atState
  following : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet
    admission.state admission.atState anchor.initial anchor.started

/-- The completed original REGISTER creates both the physical pidfd admission
and its next protocol epoch boundary at one actual returned receive state. -/
theorem completed_registration_admits_and_starts_epoch
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client)
    (tree : InvocationTreeSource.Boundary (io .server) RawOperation)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (quiet : context.quiet = SupervisorSource.Ambient (io .server))
    (guardPid : Pid) (empty : context.initial.control.registrations = RegistrationInventory.empty guardPid daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after calledAt : ResourceState)
    (actual : Fd) (payload : ByteArray) (offset count : USize) (nativeToken : Nat)
    (source : SessionCompletedReceive.Frames (io .server) tree context.descriptor state next before after
      (.write .server actual payload offset count) nativeToken calledAt)
    (frame : SessionCompletedFrames.Frame (io .server) tree context.descriptor (state.framer.feed source.bytes).frames
      state.control next.control source.readAt after (.write .server actual payload offset count) nativeToken calledAt)
    (history : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program context.descriptor state))
    (executed : (io .server).execute (ControlEffects.Receive.run context.descriptor state) before received after)
    (continued : received.val = .consumed next)
    (group : ProcessGroupId) (token : RegistrationToken)
    (parsed : parseRequestBytes frame.bytes = .ok (.register group))
    (responseParsed : Guard.Client.parseResponseBytes payload = .ok (.registered token))
    (identity : Nat) (requestedAt : ResourceState) (original : RootCacheInvariant group.value identity requestedAt none)
    (reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (ordered : reaping.ordered requestedAt source.readAt)
    (excluded : RootReapingSource.ExcludesReaping reaping identity requestedAt source.readAt) :
    Nonempty (Seed io client transport context group token identity next after) := by
  obtain ⟨index, present, _, clientParsed, anchor, anchorState, anchorWorld, anchorFollowing⟩ :=
    SessionCompletedAnchor.completed_receive_starts_epoch (io .server) tree context state next before after
      (.write .server actual payload offset count) nativeToken calledAt source frame history bounded received executed continued
  have request := Except.ok.inj (clientParsed.symm.trans parsed)
  obtain ⟨packet, packetFrame, packetResponse, packets⟩ := SessionCompletedRegistration.completed_registration_has_packet
    (io .server) tree entry treeCalls context.descriptor (state.framer.feed source.bytes).frames state.control next.control
      source.readAt after calledAt actual payload offset count nativeToken frame group token parsed responseParsed
  have sourceHistory := history
  rw [quiet] at sourceHistory
  obtain ⟨lease, admission, stateExact, worldExact, groupExact⟩ := GateAdmissionSource.returned_registration_admits_original_child
    io client transport guardPid daemonPid context.descriptor context.initial state next context.started requestedAt before source.readAt after
      empty sourceHistory source.bytes source.read packet group token (by rw [packetFrame]; exact parsed)
      packetResponse packets identity original reaping ordered excluded
  exact ⟨⟨index, present, request, lease, admission, stateExact, worldExact, groupExact, anchor,
    anchorState.trans stateExact.symm, anchorWorld.trans worldExact.symm,
    by simpa only [stateExact, worldExact] using anchorFollowing⟩⟩

end Process.SessionAdmissionSeed
