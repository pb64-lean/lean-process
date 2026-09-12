module

public import Process.ControlSourceLease
public import Process.ControlObservation
import all Process.RegistryLease
import all Process.RegistrySource

public section

namespace Process.ReleaseSourceRetirement

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention
open Process.ControlObservation

theorem release_retires_original_lease (clientIO serverIO : MonadSemantics IO world)
    (clientRuntime : Machine.LoopBoundary clientIO) (serverRuntime : Machine.LoopBoundary serverIO)
    (memory : Memory.Boundary Guard.Client.ProtocolState world clientIO)
    (clientSent clientReceived serverSent serverReceived : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary clientIO clientSent)
    (serverWrites : Channel.WriteJournalBoundary serverIO serverSent)
    (client : Guard.Client.Client) (token : RegistrationToken)
    (clientReads : Channel.ReadFrameBoundary clientIO (clientSent client.descriptor))
    (clientWrites : Channel.WriteFrameBoundary clientIO (clientReceived client.descriptor))
    (replyReads : Channel.ReadJournalBoundary clientIO clientReceived)
    (before after : world × Guard.Client.ProtocolState)
    (returned : Guard.Client.Client.CheckedRequest client (.release token))
    (success : returned.val = .ok (.release false))
    (execution : client.ExecutesRequestBody (.release token) memory.atomic before returned after)
    (descriptor : Fd) (reads : ReadJournalBoundary serverIO serverReceived)
    (native : Native serverIO (serverReceived descriptor))
    (initial : ControlEffects.Receive.State daemonPid) (started : world)
    (empty : initial.framer = Framer.empty) (dispatch : RequestDispatch serverIO descriptor initial started)
    (inputQuiet : ∀ before after, dispatch.quiet before after → serverReceived descriptor after = serverReceived descriptor before)
    (inputBaseline : serverReceived descriptor started = clientSent client.descriptor before.1)
    (inputFifo : (serverReceived descriptor dispatch.readAt).IsPrefix (clientSent client.descriptor after.1))
    (writer : CustodyWrite serverIO descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt)
    (outputBaseline : serverSent descriptor writer.readyAt = clientReceived client.descriptor before.1)
    (outputFifo : (clientReceived client.descriptor after.1).IsPrefix (serverSent descriptor writer.writtenAt))
    (base : MonadSemantics BaseIO world) (lifted : BaseLiftBoundary base serverIO)
    (errors : ExceptionBoundary IO serverIO) (names : KernelNames) (kernel : world → KernelState)
    (pidfd : ProjectedNativeBoundary names serverIO kernel) (frames : NativeFrames serverIO kernel)
    (sendFrames : WriteFrames serverIO kernel) (control : ControlRetention.NativeBoundary serverIO kernel)
    (directories : SupervisorRetention.DirectoryView world) (stderr : IO.FS.Stream)
    (ambient : SupervisorRetention.NativeBoundary base serverIO errors kernel directories stderr)
    (source : ∀ first last, dispatch.quiet first last → SupervisorSource.Ambient serverIO first last)
    (admitted : ControlEffects.Receive.State daemonPid) (admittedAt : world)
    (prior : ChannelEpoch.InputHistory serverIO descriptor (SupervisorSource.Ambient serverIO)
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
    release_transport_exposes_entry clientIO serverIO clientRuntime serverRuntime memory
      clientSent clientReceived serverSent serverReceived writes serverWrites client token clientReads clientWrites
      replyReads before after returned success execution descriptor reads native initial started empty dispatch
      inputQuiet inputBaseline inputFifo writer outputBaseline outputFifo
  have epochOwned := ControlRetention.input_history_preserves_inventory base serverIO lifted serverRuntime
    errors names kernel pidfd frames sendFrames control directories stderr ambient descriptor
    admitted initial admittedAt started inventoryOwned prior
  have firstRetained := ControlLease.input_history_retains base serverIO lifted serverRuntime errors names kernel
    pidfd frames sendFrames control directories stderr ambient descriptor admitted initial admittedAt started
    inventoryOwned prior
  have firstForward := RegistrySource.input_history_advances_inventory serverIO descriptor _ _ _ _ _ prior
  obtain ⟨nextForward, currentOwned, nextRetained⟩ := ControlSourceLease.dispatch_preserves_original_leases
    base serverIO lifted serverRuntime errors names kernel pidfd frames sendFrames control directories stderr ambient
    descriptor initial started dispatch source epochOwned
  have forward := RegistrySource.Forward.trans firstForward nextForward
  have retained := RegistryLease.Retains.trans _ _ _ _ _ _ firstForward nextForward firstRetained nextRetained
  have same := forward.retains_token_identity _ _ token original entry registered lookup
  have currentLease := retained token original entry lease registered lookup live
  rw [same.2.2] at currentLease
  obtain ⟨remaining, phase, removed, root, absent, retired⟩ := release_response_io_refines_retirement names serverIO
    kernel pidfd descriptor dispatch.current.registrations token entry lease dispatch.dispatchAt writer.readyAt
    writer.custodyTrace lookup currentLease.1 reaped responding writer.executed
  exact ⟨entry, remaining, lookup, phase, same, removed, chronological.reaped _ root,
    chronological.absent _ root absent, chronological.retired _ retired⟩

end Process.ReleaseSourceRetirement
