module

public import Process.SessionWriteCommit
public import Process.ControlSourceLease
import all Process.RegistryLease
import all Process.RegistrySource

public section

namespace Process.CommittedReleaseSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention
open Process.ControlObservation

/-- One locked RELEASE transaction and its actual public-call boundaries. -/
structure ReleaseBody (io : MonadSemantics IO world)
    (memory : Memory.Boundary Guard.Client.ProtocolState world io)
    (client : Guard.Client.Client) (token : RegistrationToken) (started finished : world) where
  before : world × Guard.Client.ProtocolState
  after : world × Guard.Client.ProtocolState
  returned : Guard.Client.Client.CheckedRequest client (.release token)
  success : returned.val = .ok (.release false)
  locking : client.ProtocolCell (fun mutex => memory.enter mutex started before.1 ∧
    memory.leave mutex after.1 finished ∧ memory.contents mutex before.1 before.2 ∧
    memory.contents mutex after.1 after.2)
  executed : client.ExecutesRequestBody (.release token) memory.atomic before returned after

theorem release_checked_has_body (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Guard.Client.ProtocolState world io)
    (client : Guard.Client.Client) (token : RegistrationToken) (started finished : world)
    (returned : Guard.Client.Client.CheckedRelease token) (success : returned.value = .ok .released)
    (executed : io.execute (client.releaseChecked token) started returned finished) :
    Nonempty (ReleaseBody io memory client token started finished) := by
  obtain ⟨checked, value, requested⟩ := ChannelEpoch.release_checked_request io client token
    started finished returned success executed
  obtain ⟨first, last, initial, final, locking, body⟩ :=
    ChannelEpoch.requestChecked_has_locked_execution io catching throwing memory client (.release token)
      started finished checked requested
  exact ⟨⟨(first, initial), (last, final), checked, value, locking, body⟩⟩

/-- Source dispatch and a suspended response write, aligned to one client epoch. -/
structure AlignedExchange (io : SessionDuplex.Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : SessionDuplex.Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (linearization : SessionDuplex.NativeLinearization world io view process clientEndpoint serverEndpoint)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (client : Guard.Client.Client) (before after : world × Guard.Client.ProtocolState) (daemonPid : Pid) where
  descriptor : Fd
  initial : ControlEffects.Receive.State daemonPid
  started : world
  empty : initial.framer = Framer.empty
  dispatch : RequestDispatch (io .server) descriptor initial started
  inputQuiet : ∀ first last, dispatch.quiet first last →
    serverReceived descriptor last = serverReceived descriptor first
  inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1
  inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1)
  writer : SessionWriteCommit.Writer (io .server) descriptor dispatch.current.registrations
    dispatch.command dispatch.dispatchAt
  sent : ∀ state, serverSent descriptor state = view.sent serverEndpoint state
  writeToken : Nat
  writeResult : SysResult USize
  commitBefore : world
  commitAfter : world
  representable : writer.offset < USize.size
  writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint writer.calledAt
  committed : linearization.committed
    (.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))
    writeToken writeResult commitBefore commitAfter
  outputBaseline : view.sent serverEndpoint writer.readyAt = clientReceived client.descriptor before.1
  outputFifo : (clientReceived client.descriptor after.1).IsPrefix (view.sent serverEndpoint commitAfter)


theorem release_commit_exposes_entry (io : SessionDuplex.Side → MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary (io .client)) (serverRuntime : Machine.LoopBoundary (io .server))
    (memory : Memory.Boundary Guard.Client.ProtocolState world (io .client))
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary (io .client) clientSent)
    (serverWrites : Channel.WriteJournalBoundary (io .server) serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary (io .client) (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary (io .client) clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary (io .server) serverReceived)
    (native : Native (io .server) (serverReceived descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch (io .server) descriptor initial started)
    (inputQuiet : ∀ before after, dispatch.quiet before after → serverReceived descriptor after = serverReceived descriptor before)
    (inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1)
    (inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (writer : SessionWriteCommit.Writer (io .server) descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (view : SessionSource.DuplexView world) (process : SessionDuplex.Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (linearization : SessionDuplex.NativeLinearization world io view process clientEndpoint serverEndpoint)
    (sent : ∀ state, serverSent descriptor state = view.sent serverEndpoint state)
    (writeToken : Nat) (writeResult : SysResult USize) (commitBefore commitAfter : world)
    (representable : writer.offset < USize.size)
    (writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint writer.calledAt)
    (committed : linearization.committed
      (.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))
      writeToken writeResult commitBefore commitAfter)
    (outputBaseline : view.sent serverEndpoint writer.readyAt = clientReceived client.descriptor before.1)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (view.sent serverEndpoint commitAfter)) :
    dispatch.command = .release token ∧ view.sent serverEndpoint commitAfter = clientReceived client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = after.2.settled ∧
      InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
        (CustodyEffects.program descriptor dispatch.current.registrations (.release token)) writer.custodyTrace ∧
      ∃ entry, dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨command, _, _⟩ := request_body_reaches_dispatch (io .client) (io .server) clientRuntime serverRuntime
    memory clientSent serverReceived writes client
    (.release token) clientReads before after returned (.release false) success execution descriptor reads native
    initial started empty dispatch inputQuiet inputBaseline inputFifo
  obtain ⟨encoding, emitted, remaining, produced, prefixBytes⟩ := writer.committed_prefix io view process
    clientEndpoint serverEndpoint linearization serverSent descriptor sent serverWrites
    dispatch.current.registrations dispatch.command dispatch.dispatchAt writeToken writeResult
    commitBefore commitAfter representable writeQuiet committed
  rw [outputBaseline] at produced
  obtain ⟨_, accepted, _, drained, _, ready, _, settled⟩ := ChannelEpoch.request_body_matches_response
    (io .client) clientRuntime memory clientReceived replyReads client (.release token) clientWrites
    before after returned (.release false) success execution
    (view.sent serverEndpoint commitAfter) emitted remaining writer.response encoding outputFifo produced prefixBytes
  have reply := (Guard.Client.Client.checkReply_release_exact token writer.response.reply false).mp accepted
  have response : writer.response = .release false := by
    cases result : writer.response <;> simp_all [Response.reply]
  have responding : InvokesWhere (CustodyEffects.Operation.Sends descriptor (.release false))
      (CustodyEffects.program descriptor dispatch.current.registrations (.release token)) writer.custodyTrace := by
    simpa only [command, response] using writer.responding
  obtain ⟨remaining, trace, released⟩ := CustodyEffects.release_send_retires descriptor
    dispatch.current.registrations token writer.custodyTrace responding
  obtain ⟨entry, lookup, phase, removed, exactTrace⟩ := GroupEffects.release_success_settles_exact_entry
    dispatch.current.registrations remaining token trace released
  exact ⟨command, drained, ready, settled, responding, entry, lookup⟩

theorem committed_release_retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary (io .client)) (serverRuntime : Machine.LoopBoundary (io .server))
    (memory : Memory.Boundary Guard.Client.ProtocolState world (io .client))
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary (io .client) clientSent)
    (serverWrites : Channel.WriteJournalBoundary (io .server) serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary (io .client) (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary (io .client) clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary (io .server) serverReceived)
    (native : Native (io .server) (serverReceived descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch (io .server) descriptor initial started)
    (inputQuiet : ∀ before after, dispatch.quiet before after → serverReceived descriptor after = serverReceived descriptor before)
    (inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1)
    (inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (writer : SessionWriteCommit.Writer (io .server) descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (view : SessionSource.DuplexView world) (process : SessionDuplex.Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (linearization : SessionDuplex.NativeLinearization world io view process clientEndpoint serverEndpoint)
    (sent : ∀ state, serverSent descriptor state = view.sent serverEndpoint state)
    (writeToken : Nat) (writeResult : SysResult USize) (commitBefore commitAfter : world)
    (representable : writer.offset < USize.size)
    (writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint writer.calledAt)
    (committed : linearization.committed
      (.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))
      writeToken writeResult commitBefore commitAfter)
    (outputBaseline : view.sent serverEndpoint writer.readyAt = clientReceived client.descriptor before.1)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (view.sent serverEndpoint commitAfter))
    (base : MonadSemantics BaseIO world) (lifted : BaseLiftBoundary base (io .server))
    (errors : ExceptionBoundary IO (io .server)) (names : KernelNames) (kernel : world → KernelState)
    (pidfd : ProjectedNativeBoundary names (io .server) kernel) (frames : NativeFrames (io .server) kernel)
    (sendFrames : WriteFrames (io .server) kernel) (control : ControlRetention.NativeBoundary (io .server) kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base (io .server) errors kernel directories stderr)
    (source : ∀ first last, dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (admitted : ControlEffects.Receive.State daemonPid) (admittedAt : world)
    (prior : ChannelEpoch.InputHistory (io .server) descriptor (SupervisorSource.Ambient (io .server))
      admitted admittedAt initial started)
    (inventoryOwned : InventoryOwnership admitted.control.registrations (kernel admittedAt))
    (original : BoundProcessGroup) (lease : Nat)
    (registered : admitted.control.registrations.findToken? token = some original)
    (live : LiveLease (kernel admittedAt) original.leaderHandle lease)
    (reaped : (kernel dispatch.dispatchAt).rootReaped (names.groupOfLease lease) = true)
    (chronological : KernelAdvance [] (kernel writer.readyAt) (kernel after.1)) :
    ∃ entry remaining,
      dispatch.current.registrations.findToken? token = some entry ∧
      entry.phase = .confirmed ∧ RegistrySource.SameIdentity original entry ∧
      dispatch.current.registrations.remove token = .ok (entry, remaining) ∧
      (kernel after.1).rootReaped (names.groupOfLease lease) = true ∧
      (kernel after.1).groupAlive (names.groupOfLease lease) = false ∧
      (kernel after.1).leaseRetired lease = true := by
  obtain ⟨command, drained, ready, settled, responding, entry, lookup⟩ :=
    release_commit_exposes_entry io clientRuntime serverRuntime memory
      clientSent clientReceived serverSent serverReceived writes serverWrites client token clientReads clientWrites
      replyReads before after returned success execution descriptor reads native initial started empty dispatch
      inputQuiet inputBaseline inputFifo writer view process clientEndpoint serverEndpoint linearization sent
      writeToken writeResult commitBefore commitAfter representable writeQuiet committed outputBaseline outputFifo
  have epochOwned := ControlRetention.input_history_preserves_inventory base (io .server) lifted serverRuntime
    errors names kernel pidfd frames sendFrames control directories stderr ambient descriptor
    admitted initial admittedAt started inventoryOwned prior
  have firstRetained := ControlLease.input_history_retains base (io .server) lifted serverRuntime errors names kernel
    pidfd frames sendFrames control directories stderr ambient descriptor admitted initial admittedAt started
    inventoryOwned prior
  have firstForward := RegistrySource.input_history_advances_inventory (io .server) descriptor _ _ _ _ _ prior
  obtain ⟨nextForward, currentOwned, nextRetained⟩ := ControlSourceLease.dispatch_preserves_original_leases
    base (io .server) lifted serverRuntime errors names kernel pidfd frames sendFrames control directories stderr ambient
    descriptor initial started dispatch source epochOwned
  have forward := RegistrySource.Forward.trans firstForward nextForward
  have retained := RegistryLease.Retains.trans _ _ _ _ _ _ firstForward nextForward firstRetained nextRetained
  have same := forward.retains_token_identity _ _ token original entry registered lookup
  have currentLease := retained token original entry lease registered lookup live
  rw [same.2.2] at currentLease
  obtain ⟨remaining, phase, removed, root, absent, retired⟩ := release_response_io_refines_retirement names (io .server)
    kernel pidfd descriptor dispatch.current.registrations token entry lease dispatch.dispatchAt writer.readyAt
    writer.custodyTrace lookup currentLease.1 reaped responding writer.executed
  exact ⟨entry, remaining, lookup, phase, same, removed, chronological.reaped _ root,
    chronological.absent _ root absent, chronological.retired _ retired⟩

theorem AlignedExchange.retires_original_lease (io : SessionDuplex.Side → MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary (io .client)) (serverRuntime : Machine.LoopBoundary (io .server))
    (memory : Memory.Boundary Guard.Client.ProtocolState world (io .client))
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary (io .client) clientSent)
    (serverWrites : Channel.WriteJournalBoundary (io .server) serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary (io .client) (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary (io .client) clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (view : SessionSource.DuplexView world) (process : SessionDuplex.Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (linearization : SessionDuplex.NativeLinearization world io view process clientEndpoint serverEndpoint)
    (exchange : AlignedExchange io view process clientEndpoint serverEndpoint linearization
      clientSent clientReceived serverSent serverReceived client before after daemonPid)
    (reads : ReadJournalBoundary (io .server) serverReceived)
    (native : Native (io .server) (serverReceived exchange.descriptor))
    (base : MonadSemantics BaseIO world) (lifted : BaseLiftBoundary base (io .server))
    (errors : ExceptionBoundary IO (io .server)) (names : KernelNames) (kernel : world → KernelState)
    (pidfd : ProjectedNativeBoundary names (io .server) kernel) (frames : NativeFrames (io .server) kernel)
    (sendFrames : WriteFrames (io .server) kernel) (control : ControlRetention.NativeBoundary (io .server) kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base (io .server) errors kernel directories stderr)
    (source : ∀ first last, exchange.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last)
    (admitted : ControlEffects.Receive.State daemonPid) (admittedAt : world)
    (prior : ChannelEpoch.InputHistory (io .server) exchange.descriptor (SupervisorSource.Ambient (io .server))
      admitted admittedAt exchange.initial exchange.started)
    (inventoryOwned : InventoryOwnership admitted.control.registrations (kernel admittedAt))
    (original : BoundProcessGroup) (lease : Nat)
    (registered : admitted.control.registrations.findToken? token = some original)
    (live : LiveLease (kernel admittedAt) original.leaderHandle lease)
    (reaped : (kernel exchange.dispatch.dispatchAt).rootReaped (names.groupOfLease lease) = true)
    (chronological : KernelAdvance [] (kernel exchange.writer.readyAt) (kernel after.1)) :
    ∃ entry remaining,
      exchange.dispatch.current.registrations.findToken? token = some entry ∧
      entry.phase = .confirmed ∧ RegistrySource.SameIdentity original entry ∧
      exchange.dispatch.current.registrations.remove token = .ok (entry, remaining) ∧
      (kernel after.1).rootReaped (names.groupOfLease lease) = true ∧
      (kernel after.1).groupAlive (names.groupOfLease lease) = false ∧
      (kernel after.1).leaseRetired lease = true := by
  exact committed_release_retires_original_lease io clientRuntime serverRuntime memory
    clientSent clientReceived serverSent serverReceived writes serverWrites client token clientReads clientWrites
    replyReads before after returned success execution exchange.descriptor reads native
    exchange.initial exchange.started exchange.empty exchange.dispatch exchange.inputQuiet exchange.inputBaseline
    exchange.inputFifo exchange.writer view process clientEndpoint serverEndpoint linearization exchange.sent
    exchange.writeToken exchange.writeResult exchange.commitBefore exchange.commitAfter exchange.representable
    exchange.writeQuiet exchange.committed exchange.outputBaseline exchange.outputFifo base lifted errors names kernel
    pidfd frames sendFrames control directories stderr ambient source admitted admittedAt prior inventoryOwned
    original lease registered live reaped chronological

theorem AlignedExchange.matches_request (io : SessionDuplex.Side → MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary (io .client)) (serverRuntime : Machine.LoopBoundary (io .server))
    (memory : Memory.Boundary Guard.Client.ProtocolState world (io .client))
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary (io .client) clientSent)
    (serverWrites : Channel.WriteJournalBoundary (io .server) serverSent)
    (client : Guard.Client.Client) (request : Request) (result : Guard.Client.Client.Result)
    (clientReads : Channel.ReadFrameBoundary (io .client) (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary (io .client) (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary (io .client) clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client request)
    (success : returned.val = .ok result)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after)
    (view : SessionSource.DuplexView world) (process : SessionDuplex.Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (linearization : SessionDuplex.NativeLinearization world io view process clientEndpoint serverEndpoint)
    (exchange : AlignedExchange io view process clientEndpoint serverEndpoint linearization
      clientSent clientReceived serverSent serverReceived client before after daemonPid)
    (reads : ReadJournalBoundary (io .server) serverReceived)
    (native : Native (io .server) (serverReceived exchange.descriptor)) :
    exchange.dispatch.command = request ∧
      Guard.Client.Client.checkReply request exchange.writer.response.reply = .ok result ∧
      view.sent serverEndpoint exchange.commitAfter = clientReceived client.descriptor after.1 ∧
      after.2.phase = .ready ∧ after.2.issued = after.2.settled := by
  obtain ⟨command, _, _⟩ := request_body_reaches_dispatch (io .client) (io .server) clientRuntime serverRuntime
    memory clientSent serverReceived writes client request clientReads before after returned result success execution
    exchange.descriptor reads native exchange.initial exchange.started exchange.empty exchange.dispatch
    exchange.inputQuiet exchange.inputBaseline exchange.inputFifo
  obtain ⟨encoding, emitted, remaining, produced, prefixBytes⟩ := exchange.writer.committed_prefix io view process
    clientEndpoint serverEndpoint linearization serverSent exchange.descriptor exchange.sent serverWrites
    exchange.dispatch.current.registrations exchange.dispatch.command exchange.dispatch.dispatchAt
    exchange.writeToken exchange.writeResult exchange.commitBefore exchange.commitAfter exchange.representable
    exchange.writeQuiet exchange.committed
  rw [exchange.outputBaseline] at produced
  obtain ⟨_, accepted, _, drained, _, ready, _, settled⟩ := ChannelEpoch.request_body_matches_response
    (io .client) clientRuntime memory clientReceived replyReads client request clientWrites
    before after returned result success execution
    (view.sent serverEndpoint exchange.commitAfter) emitted remaining exchange.writer.response encoding
    exchange.outputFifo produced prefixBytes
  exact ⟨command, accepted, drained, ready, settled⟩

end Process.CommittedReleaseSource
