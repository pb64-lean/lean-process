module

public import Process.SessionIterationUnique
public import Process.SessionAdmissionSeed
public import Process.GateLeaseSource
import all Process.RegistryRetention
import all Process.GateLeaseSource

public section

namespace Process.SessionFixedAdmission

open Process.Effect Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix Process.SessionDuplex

theorem writer_admission_returned (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId) (registration : RegistrationToken)
    (invocation : Nat) (before : world) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionIterationUnique.CustodyWriter io tree descriptor inventory (.register group) invocation before operation token calledAt)
    (response : source.writer.response = .registered registration)
    (admission : GateLeaseSource.Admission io inventory group registration before source.writer.readyAt)
    (trace : source.writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩]) :
    tree.returned (tree.left invocation)
      ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before admission.returned source.writer.readyAt := by
  obtain ⟨returned, next, accepted, actualTrace, actual⟩ :=
    source.registered_prefix io tree descriptor inventory group registration invocation before operation token calledAt response
  have event : (⟨_, CustodyEffects.Operation.register inventory group, admission.returned⟩ : Event (CustodyEffects.Operation daemonPid)) =
      ⟨_, .register inventory group, returned⟩ := (List.cons.inj (trace.symm.trans actualTrace)).1
  have result : admission.returned = returned := by cases event; rfl
  simpa only [result] using actual

/-- A completed REGISTER retains the lease acquired by its actual earlier
register call, through the response send and into the returned inventory. -/
theorem completed_writer_retains_fixed_lease (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : Machine.LoopBoundary io)
    (kernel : world → KernelState) (writes : WriteFrames io kernel) (descriptor : Fd)
    (inventory next : RegistrationInventory daemonPid) (group : ProcessGroupId) (registration : RegistrationToken)
    (invocation : Nat) (before after : world) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionIterationUnique.CustodyWriter io tree descriptor inventory (.register group) invocation before operation token calledAt)
    (response : source.writer.response = .registered registration)
    (admission : GateLeaseSource.Admission io inventory group registration before source.writer.readyAt)
    (trace : source.writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩])
    (checked : CustodyEffects.Checked (CustodyEffects.program descriptor inventory (.register group)))
    (returned : tree.returned invocation
      ((CustodyEffects.program descriptor inventory (.register group)).interpret CustodyEffects.invoke) before checked after)
    (continued : checked.val = .continue next)
    (leader : Fd) (lease : Nat)
    (lookup : admission.next.findToken? registration = some ⟨registration, group, leader, .tentative⟩)
    (live : LiveLease (kernel source.writer.readyAt) leader lease)
    (owned : InventoryOwnership admission.next (kernel source.writer.readyAt)) :
    next.findToken? registration = some ⟨registration, group, leader, .tentative⟩ ∧
      LiveLease (kernel after) leader lease ∧ InventoryOwnership next (kernel after) := by
  have registered := writer_admission_returned io tree descriptor inventory group registration invocation before operation token calledAt
    source response admission trace
  obtain ⟨same, sent, sentIO, accepted⟩ := SessionIterationUnique.registered_invocation_returns io tree descriptor inventory
    admission.next next group registration invocation before source.writer.readyAt after admission.returned registered
      admission.accepted checked returned continued
  have retained : RetainsExcept [] (kernel source.writer.readyAt) (kernel after) := by
    intro descriptor lease notClosed live
    exact send_io_preserves_existing_lease io runtime kernel writes _ _ descriptor lease _ _ sent live (tree.observed sentIO)
  exact ⟨same ▸ lookup, retained leader lease (by simp) live, same ▸ owned.frame _ _ _ retained⟩

theorem completed_writer_has_fixed_admission
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client)
    (tree : InvocationTreeSource.Boundary (io .server) RawOperation) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (next : ControlEffects.Receive.State daemonPid)
    (group : ProcessGroupId) (registration : RegistrationToken) (identity lease : Nat) (leader : Fd)
    (invocation : Nat) (before after : ResourceState) (operation : RawOperation α) (token : Nat) (calledAt : ResourceState)
    (source : SessionIterationUnique.CustodyWriter (io .server) tree descriptor inventory (.register group) invocation before operation token calledAt)
    (response : source.writer.response = .registered registration)
    (admission : GateLeaseSource.Admission (io .server) inventory group registration before source.writer.readyAt)
    (trace : source.writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩])
    (checked : CustodyEffects.Checked (CustodyEffects.program descriptor inventory (.register group)))
    (returned : tree.returned invocation
      ((CustodyEffects.program descriptor inventory (.register group)).interpret CustodyEffects.invoke) before checked after)
    (continued : checked.val = .continue next.control.registrations)
    (physical : transport.names.groupOfLease lease = identity)
    (lookup : admission.next.findToken? registration = some ⟨registration, group, leader, .tentative⟩)
    (live : LiveLease source.writer.readyAt.kernel leader lease)
    (owned : InventoryOwnership admission.next source.writer.readyAt.kernel) :
    ∃ admitted : CachedReleaseSource.Admission transport.names registration identity lease daemonPid,
      admitted.state = next ∧ admitted.atState = after ∧ admitted.original.processGroup = group := by
  obtain ⟨lookup, live, owned⟩ := completed_writer_retains_fixed_lease (io .server) tree transport.serverRuntime
    ResourceState.kernel transport.sendFrames descriptor inventory next.control.registrations group registration invocation before after operation
      token calledAt source response admission trace checked returned continued leader lease lookup live owned
  exact ⟨⟨next, after, ⟨registration, group, leader, .tentative⟩, lookup, owned, live, physical⟩, rfl, rfl, rfl⟩

theorem fixed_admission_starts_epoch
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client)
    (tree : InvocationTreeSource.Boundary (io .server) RawOperation)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after calledAt : ResourceState)
    (operation : RawOperation α) (nativeToken : Nat)
    (source : SessionCompletedReceive.Frames (io .server) tree context.descriptor state next before after operation nativeToken calledAt)
    (frame : SessionCompletedFrames.Frame (io .server) tree context.descriptor (state.framer.feed source.bytes).frames
      state.control next.control source.readAt after operation nativeToken calledAt)
    (history : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program context.descriptor state))
    (executed : (io .server).execute (ControlEffects.Receive.run context.descriptor state) before received after)
    (continued : received.val = .consumed next)
    (group : ProcessGroupId) (token : RegistrationToken) (identity lease : Nat)
    (parsed : parseRequestBytes frame.bytes = .ok (.register group))
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (stateExact : admission.state = next) (worldExact : admission.atState = after)
    (groupExact : admission.original.processGroup = group) :
    ∃ seed : SessionAdmissionSeed.Seed io client transport context group token identity next after,
      seed.lease = lease ∧ HEq seed.admission admission := by
  obtain ⟨index, present, _, clientParsed, anchor, anchorState, anchorWorld, anchorFollowing⟩ :=
    SessionCompletedAnchor.completed_receive_starts_epoch (io .server) tree context state next before after operation nativeToken calledAt
      source frame history bounded received executed continued
  have request := Except.ok.inj (clientParsed.symm.trans parsed)
  refine ⟨⟨index, present, request, lease, admission, stateExact, worldExact, groupExact, anchor,
    anchorState.trans stateExact.symm, anchorWorld.trans worldExact.symm, ?_⟩, rfl, ?_⟩
  · simpa only [stateExact, worldExact] using anchorFollowing
  · rfl

end Process.SessionFixedAdmission
