module

public import Process.RegistrationReturnSource
public import Process.CachedReleaseSource
public import Process.RootReapingSource
import all Process.ControlRetention
import all Process.RegistryRetention
import all Process.Settlement

public section

namespace Process.GateAdmissionSource

open Process.Effect Process.Settlement Process.Ownership Process.RegistryRetention
open ProcessGuard ProcessGuard.Posix Process.CustodyTransport

theorem startup_gate_has_original_register (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (partialIO : PrefixSemantics IO io) (rootNative : RootBoundary names io)
    (exceptions : ExceptionBoundary IO io) (handlers : RootAdmissionSource.HandlerFailures io exceptions)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option Managed.RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option Managed.RootEffects.Observation) ResourceState io roots partialIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option Managed.RootEffects.Observation) IO) roots.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option Managed.RootEffects.Observation) IO)
      roots.atomic prefixRoots.atomic atomicExceptions)
    (faults : RootAdmissionSource.AtomicFailures io exceptions roots atomicExceptions)
    (allocation : Memory.AllocationBoundary (Option Managed.RootEffects.Observation) ResourceState io roots)
    (spawn : LaunchResources.SpawnIdentityBoundary names io) (owner : Managed.LaunchCleanupOwner)
    (child : IO.Process.Child Managed.PipedConfig)
    (creation : owner.RootControl (fun mutex _ => LaunchResources.RootAllocationFrames io roots mutex))
    (publication : owner.RootControl (fun mutex _ => LaunchResources.RootPublicationBoundary io memory roots mutex (names.child child)))
    (signal : partialIO.Frames (RootAdmissionSource.Neutral (names.child child)) (Posix.signalProcess child.pid .kill))
    (birthBefore spawnedAt anchor before readyAt gateAt calledAt : ResourceState)
    (born : owner.BeforeSpawn io child birthBefore spawnedAt)
    (published : owner.BeforeWorkers io child spawnedAt anchor)
    (source : owner.RootControl (fun mutex _ => Nonempty (RootAdmissionSource.NativeSince names io roots atomicExceptions child mutex anchor)))
    (departing : owner.RootControl (fun mutex _ => ∀ first last, roots.leave mutex first last →
      RootAdmissionSource.Neutral (names.child child) first last))
    (directory : Fd) (name : String) (stdout : Managed.PumpEffects.Worker .stdout) (stderr : Managed.PumpEffects.Worker .stderr)
    (timeout : Nat) (ready : Managed.ReadyEffects.Accepted directory name child.pid)
    (readNative : RootStartupSource.ReadyNative io (names.child child))
    (awaited : owner.RootControl (fun mutex _ => io.execute
      (Managed.StartupEffects.awaitReady child directory name stdout stderr mutex timeout) before (.ok ready) readyAt))
    (catchIO : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (administrative : RootGateSource.AdministrativeNative io (names.child child))
    (states : Memory.Boundary Model.Managed.State ResourceState io)
    (stateFrames : ReapCellFrames io states (names.child child))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (registrar : Guard.Registration.Registrar) (supervisor : Std.Mutex Model.Managed.State)
    (group : ProcessGroupId) (registration : Guard.Registration.Registration)
    (trace : List (Event Managed.GateEffects.Operation))
    (matched : io.execute (Managed.StateEffects.advance supervisor .readyPidMatched) readyAt (.ok ()) gateAt)
    (invoked : Invokes (Managed.GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      Managed.GateEffects.Invoked io registrar child owner name operation first result last) gateAt trace calledAt) :
    group.value = child.pid ∧ registration.processGroup = group ∧ registration.ClientProperty (· = registrar.client) ∧
      ∃ (registerAt registeredAt : ResourceState) (registered : Σ token, Guard.Client.Client.Registered group token),
        registration.token = registered.1 ∧ RootCacheInvariant child.pid (names.child child) registerAt none ∧
        io.execute (registrar.client.registerChecked group) registerAt (.ok registered) registeredAt := by
  have original := RootStartupSource.startup_retains_spawned_identity names io runtime partialIO rootNative exceptions handlers
    memory roots prefixRoots atomicExceptions catching faults allocation spawn owner child creation publication signal
    birthBefore spawnedAt anchor before readyAt born published source departing directory name stdout stderr timeout ready readNative awaited
  exact RootGateSource.gate_register_starts_with_original_identity names io catchIO throwing child administrative states stateFrames
    custody registrar owner supervisor directory name ready group registration readyAt gateAt calledAt trace original matched invoked observed

theorem returned_registration_admits_original_child
    (io : SessionDuplex.Side → MonadSemantics IO ResourceState)
    (client : Guard.Client.Client) (transport : Transport io client)
    (guardPid daemonPid : Pid) (descriptor : Fd)
    (initial state next : ControlEffects.Receive.State daemonPid)
    (initializedAt requestedAt beforeRead readAt after : ResourceState)
    (empty : initial.control.registrations = RegistrationInventory.empty guardPid daemonPid)
    (history : ChannelEpoch.InputHistory (io .server) descriptor (SupervisorSource.Ambient (io .server))
      initial initializedAt state beforeRead)
    (bytes : ByteArray)
    (read : (io .server).execute
      (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
      beforeRead (.ok bytes) readAt)
    (packet : SessionServerOutput.Packet) (group : ProcessGroupId) (token : RegistrationToken)
    (parsed : parseRequestBytes packet.frame = .ok (.register group))
    (response : packet.response = .registered token)
    (packets : SessionServerOutput.PacketHistory (io .server) descriptor state.control readAt [packet] next.control after)
    (identity : Nat) (original : RootCacheInvariant group.value identity requestedAt none)
    (reaping : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (ordered : reaping.ordered requestedAt readAt)
    (excluded : RootReapingSource.ExcludesReaping reaping identity requestedAt readAt) :
    ∃ (lease : Nat) (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid),
      admission.state = next ∧ admission.atState = after ∧ admission.original.processGroup = group := by
  have initialOwned : InventoryOwnership initial.control.registrations initializedAt.kernel := by
    rw [empty]
    exact empty_inventory_ownership guardPid daemonPid initializedAt.kernel
  have beforeOwned := ControlRetention.input_history_preserves_inventory transport.base (io .server)
    transport.lifted transport.serverRuntime transport.errors transport.names ResourceState.kernel
    transport.pidfd transport.frames transport.sendFrames transport.control transport.directories
    transport.stderr transport.ambient descriptor initial state initializedAt beforeRead initialOwned history
  have readFrame := ControlRetention.read_preserves (io .server) ResourceState.kernel transport.control
    descriptor _ beforeRead readAt (.ok bytes) read
  have readOwned := beforeOwned.frame _ _ _ readFrame
  have original := RootReapingSource.interval_retains_original_identity ResourceState.kernel reaping group.value identity
    requestedAt readAt ordered excluded original.1 original.2
  obtain ⟨leader, lease, sameIdentity, registered, live, owned⟩ :=
    RegistrationReturnSource.received_registration_owns_original_lease (io .server) transport.serverRuntime
      transport.names ResourceState.kernel transport.pidfd transport.frames transport.sendFrames descriptor
      state next packet group token readAt after identity original.1 readOwned parsed response packets
  exact ⟨lease, ⟨next, after, ⟨token, group, leader, .tentative⟩, registered, owned, live, sameIdentity⟩,
    rfl, rfl, rfl⟩

end Process.GateAdmissionSource
