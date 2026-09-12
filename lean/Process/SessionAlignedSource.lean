module

public import Process.SessionDispatchBounds
public import Process.CommittedReleaseSource
import all Process.SessionEpochStart
import all Process.SessionClientCuts
import all Process.SessionEpochJournal
import all Process.SessionDuplex

public section

namespace Process.SessionAlignedSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionClientHistory Process.SessionDuplex

structure Alignment (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (clientSent clientReceived : Fd → world → List UInt8) (client : Guard.Client.Client)
    (before after : world × Guard.Client.ProtocolState) where
  exchange : CommittedReleaseSource.AlignedExchange io view process clientEndpoint serverEndpoint native
    clientSent clientReceived context.sent context.received client before after daemonPid
  descriptor : exchange.descriptor = context.descriptor
  quiet : exchange.dispatch.quiet = context.quiet
  earlier : ChannelEpoch.InputHistory (io .server) exchange.descriptor context.quiet
    context.initial context.started exchange.initial exchange.started

/-- Constructs both exchange baselines and the empty receive state from the
original initialized histories, retaining the actual committed write. -/
theorem aligned_exchange (io : Side → MonadSemantics IO world)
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
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (view.sent serverEndpoint commitAfter)) :
    ∃ alignment : Alignment io view process clientEndpoint serverEndpoint native context clientSent clientReceived client before after,
      alignment.exchange.dispatch.state = dispatch.state ∧
      alignment.exchange.dispatch.before = dispatch.before ∧
      alignment.exchange.writer.calledAt = writer.calledAt ∧
      alignment.exchange.writeToken = token ∧
      alignment.exchange.writer.payload = writer.payload ∧
      alignment.exchange.writer.offset = writer.offset ∧
      alignment.exchange.writer.count = writer.count ∧
      alignment.exchange.dispatch.current = dispatch.current ∧
      alignment.exchange.dispatch.command = dispatch.command ∧
      alignment.exchange.dispatch.dispatchAt = dispatch.dispatchAt ∧
      HEq alignment.exchange.writer writer ∧
      alignment.exchange.dispatch.selected = dispatch.selected ∧
      alignment.exchange.dispatch.readAt = dispatch.readAt ∧
      alignment.exchange.writer.custodyTrace = writer.custodyTrace ∧
      alignment.exchange.writer.response = writer.response ∧
      alignment.exchange.writer.readyAt = writer.readyAt ∧
      alignment.exchange.dispatch.frames = dispatch.frames ∧
      alignment.exchange.dispatch.receiveTrace = dispatch.receiveTrace := by
  obtain ⟨encoding, emitted, remaining, output, checked⟩ := writer.committed_prefix io view process clientEndpoint serverEndpoint native
    context.sent context.descriptor serverSentObserved context.writes dispatch.current.registrations dispatch.command dispatch.dispatchAt
    token result commitBefore commitAfter representable writeQuiet committed
  have allJournals := context.source.journals context.clientSent context.clientReceived context.first context.last context.client
  have clientReceivedExactly : clientReceived client.descriptor after.1 = replyBytes context.client := by
    rw [clientReceivedObserved, atEnd, allJournals.2, context.clientReceivedEmpty, List.nil_append]
  have nativeOutput : view.sent serverEndpoint commitAfter = context.sent context.descriptor writer.readyAt ++ emitted := by
    rw [serverSentObserved]
    exact output
  obtain ⟨count, counted, anchor, outputBaseline⟩ := SessionDispatchBounds.dispatch_has_epoch_boundaries (io .server) context dispatch
    sameQuiet writer readBeforeEnd encoding (view.sent serverEndpoint commitAfter) emitted remaining nativeOutput checked
    (by rw [← clientReceivedExactly]; exact outputFifo)
  have countEq : count = prior.length := by
    rw [packets, List.length_append, List.length_singleton] at counted
    omega
  have taken : context.client.take count = prior := by
    rw [countEq, packets, List.take_left]
  have priorJournals := priorSource.journals context.clientSent context.clientReceived context.first (context.position before.1) prior
  have inputBaseline : context.received context.descriptor anchor.started = clientSent client.descriptor before.1 := by
    rw [anchor.consumed, taken, clientSentObserved, priorJournals.1, context.clientSentEmpty, List.nil_append]
  have outputBaseline : view.sent serverEndpoint writer.readyAt = clientReceived client.descriptor before.1 := by
    rw [← serverSentObserved, outputBaseline, taken, clientReceivedObserved, priorJournals.2,
      context.clientReceivedEmpty, List.nil_append]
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
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Process.SessionAlignedSource
