module

public import Process.SessionAlignedSource
import all Process.SessionEpochStart
import all Process.SessionClientCuts
import all Process.SessionEpochJournal
import all Process.SessionStreamLaws

public section

namespace Process.SessionPositionBounds

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory Process.SessionDuplex

theorem appended_input_after_start (sent : Nat → List UInt8)
    (monotone : ∀ first last, first ≤ last → (sent first).IsPrefix (sent last))
    (started consumedAt : Nat) (message : List UInt8) (nonempty : message ≠ [])
    (fifo : (sent started ++ message).IsPrefix (sent consumedAt)) : started < consumedAt := by
  by_cases ordered : started < consumedAt
  · exact ordered
  have earlier := monotone consumedAt started (by omega)
  have bound := (fifo.trans earlier).length_le
  have positive : 0 < message.length := List.length_pos_iff.mpr nonempty
  simp only [List.length_append] at bound
  omega

theorem response_started_before_return (received : Nat → List UInt8)
    (monotone : ∀ first last, first ≤ last → (received first).IsPrefix (received last))
    (readyAt returnedAt : Nat) (baseline message : List UInt8) (nonempty : message ≠ [])
    (consumed : received returnedAt = baseline ++ message)
    (fifo : (received readyAt).IsPrefix baseline) : readyAt < returnedAt := by
  by_cases ordered : readyAt < returnedAt
  · exact ordered
  have earlier := monotone returnedAt readyAt (by omega)
  rw [consumed] at earlier
  have bound := (earlier.trans fifo).length_le
  have positive : 0 < message.length := List.length_pos_iff.mpr nonempty
  simp only [List.length_append] at bound
  omega

/-- A source-dispatched request has consumed bytes emitted strictly after the
client entered that transaction. -/
theorem request_body_precedes_dispatch (io : Side → MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary (io .client))
    (memory : Memory.Boundary Guard.Client.ProtocolState world (io .client))
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (clientSent : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary (io .client) clientSent)
    (client : Guard.Client.Client) (request : Request)
    (clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor))
    (before after : world × Guard.Client.ProtocolState) (returned : Guard.Client.Client.CheckedRequest client request)
    (result : Guard.Client.Client.Result) (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after)
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty)
    (dispatch : ControlObservation.RequestDispatch (io .server) context.descriptor initial started)
    (silent : ∀ before after, dispatch.quiet before after → context.received context.descriptor after = context.received context.descriptor before)
    (baseline : context.received context.descriptor started = clientSent client.descriptor before.1)
    (fifo : (context.received context.descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (observed : ∀ state, clientSent client.descriptor state = context.clientSent (context.position state)) :
    context.position before.1 < context.position dispatch.dispatchAt := by
  obtain ⟨⟨encoding⟩, emitted⟩ := ChannelEpoch.request_body_emits_request (io .client) clientRuntime memory clientSent writes
    client request clientReads before after returned result success execution
  obtain ⟨_, consumed, _⟩ := ControlObservation.request_body_reaches_dispatch (io .client) (io .server)
    clientRuntime context.runtime memory clientSent context.received writes client request clientReads before after returned result success execution
    context.descriptor context.reads context.inputNative initial started empty dispatch silent baseline fifo
  have input := context.inputFifo dispatch.dispatchAt
  rw [consumed, emitted, observed] at input
  exact appended_input_after_start context.clientSent context.sentMonotone _ _ request.encode.toList
    (SessionStreamLaws.requestCode.nonempty _ ⟨request, ⟨encoding⟩, rfl⟩) input

/-- The current checked reply cannot have been consumed before its original
source writer entered the response operation. -/
theorem writer_precedes_client_return (io : MonadSemantics IO world)
    (context : SessionEpochStart.Context io daemonPid)
    (before after readyAt : world) (prior : List Packet) (current : Packet)
    (packets : context.client = prior ++ [current])
    (priorSource : SessionClientCuts.Packets context.clientSent context.clientReceived context.first prior (context.position before))
    (atEnd : context.position after = context.last)
    (baseline : context.sent context.descriptor readyAt = context.clientReceived (context.position before)) :
    context.position readyAt < context.position after := by
  have previous := priorSource.journals context.clientSent context.clientReceived context.first (context.position before) prior
  have completed := context.source.journals context.clientSent context.clientReceived context.first context.last context.client
  have consumed : context.clientReceived (context.position after) =
      context.clientReceived (context.position before) ++ current.bytes := by
    rw [atEnd, completed.2, previous.2, packets]
    simp only [replyBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have fifo := context.outputFifo readyAt
  rw [baseline] at fifo
  exact response_started_before_return context.clientReceived context.receivedMonotone _ _ _ current.bytes
    (SessionStreamLaws.responseCode.nonempty _ ⟨current.reply, current.parsed⟩) consumed fifo

end Process.SessionPositionBounds
