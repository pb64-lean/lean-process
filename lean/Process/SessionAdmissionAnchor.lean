module

public import Process.SessionAlignedSource
public import Process.SessionAnchorExtension
import all Process.SessionEpochStart
import all Process.SessionEpochJournal
import all Process.SessionDuplex

public section

namespace Process.SessionAdmissionAnchor

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory Process.SessionDuplex

theorem dispatch_anchor_after_admission (io : MonadSemantics IO world)
    (context : SessionEpochStart.Context io daemonPid)
    (dispatch : ControlObservation.RequestDispatch io context.descriptor context.initial context.started)
    (quiet : dispatch.quiet = context.quiet)
    (writer : SessionWriteCommit.Writer io context.descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (ordered : context.position dispatch.readAt ≤ context.last)
    (encoding : Response.Encoding writer.response) (produced emitted remaining : List UInt8)
    (nativeOutput : produced = context.sent context.descriptor writer.readyAt ++ emitted)
    (checkedWrite : emitted ++ remaining = encoding.val.toList)
    (fifo : (replyBytes context.client).IsPrefix produced)
    (admission initial : ControlEffects.Receive.State daemonPid) (admitted started : world)
    (initialCount : Nat) (initialBound : initialCount ≤ context.client.length)
    (seed : SessionEpochStart.Anchor context initial started initialCount)
    (origin : ChannelEpoch.InputHistory io context.descriptor context.quiet admission admitted seed.initial seed.started)
    (suffix : ChannelEpoch.InputHistory io context.descriptor context.quiet initial started dispatch.state dispatch.before) :
    ∃ count, count + 1 = context.client.length ∧
      ∃ anchor : SessionEpochStart.Anchor context dispatch.state dispatch.before count,
        context.sent context.descriptor writer.readyAt = replyBytes (context.client.take count) ∧
        ChannelEpoch.InputHistory io context.descriptor context.quiet admission admitted anchor.initial anchor.started := by
  obtain ⟨count, counted, old, output⟩ := SessionDispatchBounds.dispatch_has_epoch_boundaries io context dispatch quiet writer ordered
    encoding produced emitted remaining nativeOutput checkedWrite fifo
  obtain ⟨chunk, _, read⟩ := SessionWriterBounds.dispatch_read io context.descriptor context.initial context.started dispatch
  obtain ⟨freshCount, _, anchor, inherited⟩ := SessionAnchorExtension.extend_anchor context admission initial dispatch.state
    admitted started dispatch.before initialCount initialBound seed origin suffix (Nat.le_trans (context.ioOrdered read) ordered)
  have sameBytes : old.packets.flatMap SessionServerOutput.Packet.bytes = anchor.packets.flatMap SessionServerOutput.Packet.bytes := by
    rw [← old.output, ← anchor.output]
  have sameCount := SessionDispatchBounds.server_packet_count_eq old.packets anchor.packets sameBytes
  rw [old.counted, anchor.counted] at sameCount
  subst freshCount
  exact ⟨count, counted, anchor, output, inherited⟩

/-- The current exchange can be anchored downstream of the same source
registration, retaining all actual native writer observations. -/
theorem aligned_after_admission (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (clientSent clientReceived : Fd → world → List UInt8) (client : Guard.Client.Client)
    (before after : world × Guard.Client.ProtocolState)
    (clientSentObserved : ∀ state, clientSent client.descriptor state = context.clientSent (context.position state))
    (clientReceivedObserved : ∀ state, clientReceived client.descriptor state = context.clientReceived (context.position state))
    (atEnd : context.position after.1 = context.last)
    (prior : List Packet) (current : Packet) (packets : context.client = prior ++ [current])
    (priorSource : SessionClientCuts.Packets context.clientSent context.clientReceived context.first prior (context.position before.1))
    (dispatch : ControlObservation.RequestDispatch (io .server) context.descriptor context.initial context.started)
    (sameQuiet : dispatch.quiet = context.quiet)
    (writer : SessionWriteCommit.Writer (io .server) context.descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (readBeforeEnd : context.position dispatch.readAt ≤ context.last)
    (serverSentObserved : ∀ state, context.sent context.descriptor state = view.sent serverEndpoint state)
    (token : Nat) (result : SysResult USize) (commitBefore commitAfter : world)
    (representable : writer.offset < USize.size)
    (writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint writer.calledAt)
    (committed : native.committed (.write .server context.descriptor writer.payload
      (USize.ofNat writer.offset) (USize.ofNat writer.count)) token result commitBefore commitAfter)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (view.sent serverEndpoint commitAfter))
    (admission initial : ControlEffects.Receive.State daemonPid) (admitted started : world)
    (initialCount : Nat) (initialBound : initialCount ≤ context.client.length)
    (seed : SessionEpochStart.Anchor context initial started initialCount)
    (origin : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet admission admitted seed.initial seed.started)
    (suffix : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet initial started dispatch.state dispatch.before) :
    ∃ alignment : SessionAlignedSource.Alignment io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after,
      ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet admission admitted alignment.exchange.initial alignment.exchange.started ∧
      alignment.exchange.dispatch.dispatchAt = dispatch.dispatchAt ∧
      alignment.exchange.writer.readyAt = writer.readyAt ∧
      alignment.exchange.writer.calledAt = writer.calledAt ∧
      alignment.exchange.writeToken = token := by
  obtain ⟨encoding, emitted, remaining, output, checked⟩ := writer.committed_prefix io view process clientEndpoint serverEndpoint native
    context.sent context.descriptor serverSentObserved context.writes dispatch.current.registrations dispatch.command dispatch.dispatchAt
    token result commitBefore commitAfter representable writeQuiet committed
  have allJournals := context.source.journals context.clientSent context.clientReceived context.first context.last context.client
  have clientReceivedExactly : clientReceived client.descriptor after.1 = replyBytes context.client := by
    rw [clientReceivedObserved, atEnd, allJournals.2, context.clientReceivedEmpty, List.nil_append]
  have nativeOutput : view.sent serverEndpoint commitAfter = context.sent context.descriptor writer.readyAt ++ emitted := by
    rw [serverSentObserved]
    exact output
  obtain ⟨count, counted, anchor, outputBaseline, inherited⟩ := dispatch_anchor_after_admission (io .server) context dispatch
    sameQuiet writer readBeforeEnd encoding (view.sent serverEndpoint commitAfter) emitted remaining nativeOutput checked
    (by rw [← clientReceivedExactly]; exact outputFifo) admission initial admitted started initialCount initialBound seed origin suffix
  have countEq : count = prior.length := by
    rw [packets, List.length_append, List.length_singleton] at counted
    omega
  have taken : context.client.take count = prior := by rw [countEq, packets, List.take_left]
  have priorJournals := priorSource.journals context.clientSent context.clientReceived context.first (context.position before.1) prior
  have inputBaseline : context.received context.descriptor anchor.started = clientSent client.descriptor before.1 := by
    rw [anchor.consumed, taken, clientSentObserved, priorJournals.1, context.clientSentEmpty, List.nil_append]
  have outputBaseline : view.sent serverEndpoint writer.readyAt = clientReceived client.descriptor before.1 := by
    rw [← serverSentObserved, outputBaseline, taken, clientReceivedObserved, priorJournals.2, context.clientReceivedEmpty, List.nil_append]
  have inputFifo : (context.received context.descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1) := by
    rw [clientSentObserved, atEnd]
    exact (context.inputFifo _).trans (context.sentMonotone _ _ readBeforeEnd)
  let alignedDispatch : ControlObservation.RequestDispatch (io .server) context.descriptor anchor.initial anchor.started := {
    state := dispatch.state, before := dispatch.before, readAt := dispatch.readAt, dispatchAt := dispatch.dispatchAt,
    quiet := context.quiet, history := anchor.following, frames := dispatch.frames, receiveTrace := dispatch.receiveTrace,
    receiving := dispatch.receiving, received := dispatch.received, frameTrace := dispatch.frameTrace,
    current := dispatch.current, selected := dispatch.selected, selecting := dispatch.selecting, framed := dispatch.framed,
    command := dispatch.command, dispatchTrace := dispatch.dispatchTrace, dispatching := dispatch.dispatching }
  exact ⟨⟨{
    descriptor := context.descriptor, initial := anchor.initial, started := anchor.started, empty := anchor.empty,
    dispatch := alignedDispatch, inputQuiet := fun first last quiet => (context.silent first last quiet).2,
    inputBaseline, inputFifo, writer, sent := serverSentObserved, writeToken := token, writeResult := result,
    commitBefore, commitAfter, representable, writeQuiet, committed, outputBaseline, outputFifo }, rfl, rfl, anchor.earlier⟩,
    inherited, rfl, rfl, rfl, rfl⟩

theorem reanchor_existing (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (clientSent clientReceived : Fd → world → List UInt8) (client : Guard.Client.Client)
    (before after : world × Guard.Client.ProtocolState)
    (clientSentObserved : ∀ state, clientSent client.descriptor state = context.clientSent (context.position state))
    (clientReceivedObserved : ∀ state, clientReceived client.descriptor state = context.clientReceived (context.position state))
    (atEnd : context.position after.1 = context.last)
    (prior : List Packet) (current : Packet) (packets : context.client = prior ++ [current])
    (priorSource : SessionClientCuts.Packets context.clientSent context.clientReceived context.first prior (context.position before.1))
    (existing : SessionAlignedSource.Alignment io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after)
    (writerBeforeEnd : context.position existing.exchange.writer.readyAt ≤ context.last)
    (admission initial : ControlEffects.Receive.State daemonPid) (admitted started : world)
    (initialCount : Nat) (initialBound : initialCount ≤ context.client.length)
    (seed : SessionEpochStart.Anchor context initial started initialCount)
    (origin : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet admission admitted seed.initial seed.started)
    (suffix : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet initial started existing.exchange.dispatch.state existing.exchange.dispatch.before) :
    ∃ alignment : SessionAlignedSource.Alignment io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after,
      ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet admission admitted alignment.exchange.initial alignment.exchange.started ∧
      alignment.exchange.dispatch.dispatchAt = existing.exchange.dispatch.dispatchAt ∧
      alignment.exchange.writer.readyAt = existing.exchange.writer.readyAt ∧
      alignment.exchange.writer.calledAt = existing.exchange.writer.calledAt ∧
      alignment.exchange.writeToken = existing.exchange.writeToken := by
  rcases existing with ⟨exchange, descriptorEq, quietEq, earlier⟩
  rcases exchange with ⟨descriptor, oldInitial, oldStarted, empty, dispatch, inputQuiet, inputBaseline, inputFifo,
    writer, sent, writeToken, writeResult, commitBefore, commitAfter, representable, writeQuiet, committed, outputBaseline, outputFifo⟩
  dsimp only at descriptorEq quietEq earlier writerBeforeEnd suffix ⊢
  subst descriptor
  have following := dispatch.history
  rw [quietEq] at following
  let global : ControlObservation.RequestDispatch (io .server) context.descriptor context.initial context.started := {
    state := dispatch.state, before := dispatch.before, readAt := dispatch.readAt, dispatchAt := dispatch.dispatchAt,
    quiet := context.quiet,
    history := ChannelEpoch.InputHistory.append _ _ _ _ _ _ _ _ _ earlier following,
    frames := dispatch.frames, receiveTrace := dispatch.receiveTrace, receiving := dispatch.receiving, received := dispatch.received,
    frameTrace := dispatch.frameTrace, current := dispatch.current, selected := dispatch.selected,
    selecting := dispatch.selecting, framed := dispatch.framed, command := dispatch.command,
    dispatchTrace := dispatch.dispatchTrace, dispatching := dispatch.dispatching }
  have framed := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered
    ControlEffects.Frames.invoke dispatch.readAt dispatch.dispatchAt dispatch.frameTrace dispatch.framed
  have responded := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered
    CustodyEffects.invoke dispatch.dispatchAt writer.readyAt writer.custodyTrace writer.executed
  exact aligned_after_admission io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after
    clientSentObserved clientReceivedObserved atEnd prior current packets priorSource global rfl writer
    (Nat.le_trans framed (Nat.le_trans responded writerBeforeEnd)) sent writeToken writeResult commitBefore commitAfter
    representable writeQuiet committed outputFifo admission initial admitted started initialCount initialBound seed origin suffix

end Process.SessionAdmissionAnchor
