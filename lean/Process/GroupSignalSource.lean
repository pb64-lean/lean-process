module

public import Process.SourceEntry
public import Process.CustodyTransport
import all Process.ControlLease
import all Process.RegistryLease
import all Process.RegistrySource
import all ProcessGuard.GroupEffects
import all ProcessGuard.Posix
import all Process.Effect

public section

namespace Process.GroupSignalSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryLease
open Process.RegistryRetention

def signalKind : ManagedSignal → GroupSignal
  | .term => .term
  | .kill => .kill

private theorem pidfd_signal_entry (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (native : SourceEntry.Boundary io partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (descriptor actual : Fd) (kind : GroupSignal) (number : Int32) (flags : UInt32)
    (before calledAt : world)
    (called : native.calls (Posix.signalPidfdGroup descriptor kind)
      (.send actual number flags) before calledAt) :
    actual = descriptor ∧ number = PidfdEffects.signalNumber kind ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  rcases native.bind_inv called with original | ⟨middle, returned, prior, final⟩
  · obtain ⟨trace, invoked, observed⟩ := SourceEntry.checked_entry_has_source_invocation io partialIO
      PidfdEffects.invoke native (PidfdEffects.signal descriptor kind) (.send actual number flags) before calledAt original
    unfold PidfdEffects.signal at invoked
    split at invoked
    · cases invoked
    · cases invoked with
      | here => cases observed; exact ⟨rfl, rfl, rfl, rfl⟩
      | step remaining => cases remaining
  · exact False.elim (native.pure_inv final)

/-- Both client requests and supervisor shutdown use this interpreter. Its
native signal call receives the confirmed registry entry's exact descriptor. -/
theorem signal_entry_is_confirmed (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (native : SourceEntry.Boundary io partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (kind : ManagedSignal) (descriptor : Fd) (number : Int32) (flags : UInt32)
    (before calledAt : world)
    (called : native.calls ((GroupEffects.signalProgram inventory token kind).interpret GroupEffects.invoke)
      (.send descriptor number flags) before calledAt) :
    ∃ entry, inventory.findToken? token = some entry ∧ entry.phase = .confirmed ∧
      descriptor = entry.leaderHandle ∧ number = PidfdEffects.signalNumber (signalKind kind) ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  unfold GroupEffects.signalProgram at called
  split at called
  · exact False.elim (native.pure_inv called)
  · rename_i entry found
    dsimp only at called
    split at called
    · exact False.elim (native.pure_inv called)
    · rename_i confirmed
      rcases native.bind_inv called with signal | ⟨middle, returned, prior, final⟩
      · have entered : native.calls (Posix.signalPidfdGroup entry.leaderHandle (signalKind kind))
          (.send descriptor number flags) before calledAt := by
          cases kind <;> exact signal
        obtain ⟨same, signal, group, world⟩ := pidfd_signal_entry io partialIO native
          entry.leaderHandle descriptor (signalKind kind) number flags before calledAt entered
        exact ⟨entry, found, confirmed, same, signal, group, world⟩
      · exact False.elim (native.pure_inv final)

theorem signal_entry_retains_original_lease (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (native : SourceEntry.Boundary io partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (kernel : world → KernelState) (initial current : RegistrationInventory daemonPid)
    (started before calledAt : world) (forward : RegistrySource.Forward initial current)
    (retains : Retains initial current (kernel started) (kernel before))
    (token : RegistrationToken) (original : BoundProcessGroup) (lease : Nat)
    (registered : initial.findToken? token = some original)
    (live : LiveLease (kernel started) original.leaderHandle lease)
    (kind : ManagedSignal) (descriptor : Fd) (number : Int32) (flags : UInt32)
    (called : native.calls ((GroupEffects.signalProgram current token kind).interpret GroupEffects.invoke)
      (.send descriptor number flags) before calledAt) :
    ∃ entry, current.findToken? token = some entry ∧ entry.phase = .confirmed ∧
      RegistrySource.SameIdentity original entry ∧ LiveLease (kernel calledAt) descriptor lease ∧
      descriptor = original.leaderHandle ∧ number = PidfdEffects.signalNumber (signalKind kind) ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  obtain ⟨entry, present, confirmed, descriptorEq, numberEq, flagsEq, sameWorld⟩ :=
    signal_entry_is_confirmed io partialIO native current token kind descriptor number flags before calledAt called
  have same := forward.retains_token_identity initial current token original entry registered present
  have retained := retains token original entry lease registered present live
  have originalDescriptor := descriptorEq.trans same.2.2.symm
  refine ⟨entry, present, confirmed, same, ?_, originalDescriptor, numberEq, flagsEq, sameWorld⟩
  rw [sameWorld, originalDescriptor]
  exact retained

theorem input_history_signal_uses_original_lease
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (partialIO : PrefixSemantics IO (io .server))
    (native : SourceEntry.Boundary (io .server) partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (controlDescriptor : Fd) (initial current : ControlEffects.Receive.State daemonPid)
    (started before calledAt : Settlement.ResourceState)
    (history : ChannelEpoch.InputHistory (io .server) controlDescriptor (SupervisorSource.Ambient (io .server))
      initial started current before)
    (owned : InventoryOwnership initial.control.registrations started.kernel)
    (token : RegistrationToken) (original : BoundProcessGroup) (lease : Nat)
    (registered : initial.control.registrations.findToken? token = some original)
    (live : LiveLease started.kernel original.leaderHandle lease)
    (kind : ManagedSignal) (descriptor : Fd) (number : Int32) (flags : UInt32)
    (called : native.calls ((GroupEffects.signalProgram current.control.registrations token kind).interpret GroupEffects.invoke)
      (.send descriptor number flags) before calledAt) :
    ∃ entry, current.control.registrations.findToken? token = some entry ∧ entry.phase = .confirmed ∧
      RegistrySource.SameIdentity original entry ∧ LiveLease calledAt.kernel descriptor lease ∧
      descriptor = original.leaderHandle ∧ number = PidfdEffects.signalNumber (signalKind kind) ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  have forward := RegistrySource.input_history_advances_inventory (io .server) controlDescriptor
    (SupervisorSource.Ambient (io .server)) initial current started before history
  have retained := ControlLease.input_history_retains transport.base (io .server) transport.lifted
    transport.serverRuntime transport.errors transport.names Settlement.ResourceState.kernel
    transport.pidfd transport.frames transport.sendFrames transport.control transport.directories
    transport.stderr transport.ambient controlDescriptor initial current started before owned history
  exact signal_entry_retains_original_lease (io .server) partialIO native Settlement.ResourceState.kernel
    initial.control.registrations current.control.registrations started before calledAt forward retained
    token original lease registered live kind descriptor number flags called

end Process.GroupSignalSource
