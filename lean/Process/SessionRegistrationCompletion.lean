module

public import Process.SessionRegistrationSource
public import Process.SessionChosenCompletion
import all Process.SessionInitializedSource
import all Process.SessionTransportSource

public section

namespace Process.SessionRegistrationCompletion

open Process.Effect Process.Settlement Process.Ownership Process.RegistryRetention Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix

private theorem completed_request_has_fixed_admission
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client)
    (tree : InvocationTreeSource.Boundary (io .server) RawOperation) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (next : ControlEffects.Receive.State daemonPid)
    (group : ProcessGroupId) (registration : RegistrationToken) (identity lease : Nat) (leader : Fd)
    (request : Request) (command : request = .register group)
    (invocation : Nat) (before after : ResourceState) (operation : RawOperation α) (token : Nat) (calledAt : ResourceState)
    (source : SessionIterationUnique.CustodyWriter (io .server) tree descriptor inventory request invocation before operation token calledAt)
    (response : source.writer.response = .registered registration)
    (admission : GateLeaseSource.Admission (io .server) inventory group registration before source.writer.readyAt)
    (trace : source.writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩])
    (checked : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (returned : tree.returned invocation
      ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke) before checked after)
    (continued : checked.val = .continue next.control.registrations)
    (physical : transport.names.groupOfLease lease = identity)
    (lookup : admission.next.findToken? registration = some ⟨registration, group, leader, .tentative⟩)
    (live : LiveLease source.writer.readyAt.kernel leader lease)
    (owned : InventoryOwnership admission.next source.writer.readyAt.kernel) :
    ∃ admitted : CachedReleaseSource.Admission transport.names registration identity lease daemonPid,
      admitted.state = next ∧ admitted.atState = after ∧ admitted.original.processGroup = group := by
  subst request
  exact SessionFixedAdmission.completed_writer_has_fixed_admission io client transport tree descriptor inventory next
    group registration identity lease leader invocation before after operation token calledAt source response admission trace
    checked returned continued physical lookup live owned

/-- Completing the original receive preserves its already acquired lease in
the exact returned registry and world. -/
theorem completed_registration_has_fixed_admission
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (registration : SessionRegistrationSource.Registration io client transport native group token identity started finished body)
    (next : ControlEffects.Receive.State native.initial.daemonPid) (completedAt : ResourceState)
    (completed : SessionChosenCompletion.Completion io client transport native body.before body.after registration.observed next completedAt) :
    ∃ admitted : CachedReleaseSource.Admission transport.names token identity registration.lease native.initial.daemonPid,
      admitted.state = next ∧ admitted.atState = completedAt ∧ admitted.original.processGroup = group := by
  let source : SessionIterationUnique.CustodyWriter (io .server) native.serverScope.tree registration.observed.source.descriptor
      registration.observed.source.dispatch.current.registrations registration.observed.source.dispatch.command
      (native.serverScope.tree.left registration.observed.frameInvocation) registration.observed.source.dispatch.dispatchAt
      registration.observed.operation registration.observed.token registration.observed.calledAt := {
    writer := registration.observed.source.writer, leaf := registration.observed.custodyLeaf,
    path := registration.observed.custodyPath, entered := registration.observed.sendEntered,
    called := registration.observed.writeCall, same := heq_of_eq registration.observed.writeOperation }
  exact completed_request_has_fixed_admission io client transport native.serverScope.tree registration.observed.source.descriptor
    registration.observed.source.dispatch.current.registrations next group token identity registration.lease registration.leader
    registration.observed.source.dispatch.command registration.command (native.serverScope.tree.left registration.observed.frameInvocation)
    registration.observed.source.dispatch.dispatchAt completedAt registration.observed.operation registration.observed.token
    registration.observed.calledAt source registration.response registration.admission registration.trace
    completed.custody completed.returned completed.continued registration.identity registration.lookup registration.live registration.owned

end Process.SessionRegistrationCompletion
