module

public import Process.SessionRequestSource
import all Process.SessionInitializedSource

public section

namespace Process.SessionObservedPosition

open Process.Effect Process.Settlement Process.SessionDuplex ProcessGuard ProcessGuard.Posix

theorem earlier_index_precedes_call (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (firstBefore firstAfter lastBefore lastAfter : ResourceState × Guard.Client.ProtocolState)
    (first : SessionRequestSource.Observation io client transport native firstBefore firstAfter)
    (last : SessionRequestSource.Observation io client transport native lastBefore lastAfter)
    (indices : native.serverScope.positions.index first.token < native.serverScope.positions.index last.token) :
    native.timeline.position first.calledAt < native.timeline.position last.calledAt := by
  by_cases ordered : native.timeline.position first.calledAt < native.timeline.position last.calledAt
  · exact ordered
  · have firstOwner : first.operation.side = .server := by rw [first.writeOperation]; rfl
    have lastOwner : last.operation.side = .server := by rw [last.writeOperation]; rfl
    have reverse : native.serverScope.position last.calledAt ≤ native.serverScope.position first.calledAt := by
      rw [native.serverPosition]
      omega
    have reversed := native.serverScope.positions.ordered
      (native.serverScope.root lastOwner last.began) (native.serverScope.root firstOwner first.began) reverse
    omega

theorem earlier_read_within_context (io : Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (firstBefore firstAfter lastBefore lastAfter : ResourceState × Guard.Client.ProtocolState)
    (first : SessionRequestSource.Observation io client transport native firstBefore firstAfter)
    (last : SessionRequestSource.Observation io client transport native lastBefore lastAfter)
    (indices : native.serverScope.positions.index first.token < native.serverScope.positions.index last.token) :
    last.context.position first.source.dispatch.readAt ≤ last.context.last := by
  have calls := earlier_index_precedes_call io client transport native firstBefore firstAfter lastBefore lastAfter first last indices
  have responding := SessionWriterBounds.observations_ordered (io .server) native.timeline.position
    (fun actual => native.timeline.completed_ordered actual) CustodyEffects.invoke
    first.source.dispatch.dispatchAt first.source.writer.readyAt first.source.writer.custodyTrace first.source.writer.executed
  have writing := SessionWriterBounds.observations_ordered (io .server) native.timeline.position
    (fun actual => native.timeline.completed_ordered actual) WriteEffects.invoke
    first.source.writer.readyAt first.source.writer.calledAt first.source.writer.writeTrace first.source.writer.observed
  rw [first.writeCall] at writing
  calc
    _ = native.timeline.position first.source.dispatch.readAt := congrFun last.contextPosition _
    _ = native.timeline.position first.source.dispatch.dispatchAt := congrArg native.timeline.position first.atRead.symm
    _ ≤ native.timeline.position first.source.writer.readyAt := responding
    _ ≤ native.timeline.position first.calledAt := writing
    _ ≤ native.timeline.position last.calledAt := Nat.le_of_lt calls
    _ ≤ native.timeline.position lastAfter.1 := last.calledBeforeReturn
    _ = last.context.last := (congrFun last.contextPosition _).symm.trans last.atEnd

end Process.SessionObservedPosition
