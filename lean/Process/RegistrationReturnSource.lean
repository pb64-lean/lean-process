module

public import Process.SessionServerOutput
public import Process.RegistryLease
import all Process.RegistryLease
import all Process.RegistryRetention
import all ProcessGuard.CustodyEffects
import all ProcessGuard.ControlEffects
import all Process.SessionServerOutput

public section

namespace Process.RegistrationReturnSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

theorem register_continuation_returns (descriptor : Fd)
    (inventory admitted final : RegistrationInventory daemonPid) (group : ProcessGroupId) (token : RegistrationToken)
    (registered : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (accepted : registered.val = .registered token admitted)
    (remaining : List (Event (CustodyEffects.Operation daemonPid)))
    (executed : Executes (CustodyEffects.program descriptor inventory (.register group))
      (⟨_, .register inventory group, registered⟩ :: remaining) (.continue final)) : final = admitted := by
  cases executed with
  | call continued =>
    simp only [accepted] at continued
    cases continued with
    | call finished =>
      dsimp only at finished
      split at finished
      · cases finished; rfl
      · cases finished

private theorem invokes_before_last {Op : Type → Type} (source : Program Op α)
    (earlier : List (Event Op)) (operation : Op β) (result : β) (value : α)
    (executed : Executes source (earlier ++ [⟨β, operation, result⟩]) value) : Invokes source earlier operation := by
  induction earlier generalizing source with
  | nil => cases executed; exact .here
  | cons event earlier ih =>
    cases executed with
    | call executed => exact .step (ih _ executed)

private theorem selects {Op : Type → Type} (source : Program Op α) (trace : List (Event Op))
    (operation : Op β) (predicate : ∀ {γ}, Op γ → Prop) (selected : predicate operation)
    (invoked : Invokes source trace operation) : InvokesWhere predicate source trace := by
  induction invoked with
  | here => exact .here selected
  | step invoked ih => exact .step (ih selected)

private theorem done_trace_empty {Op : Type → Type} (value returned : α) (trace : List (Event Op))
    (executed : Executes (.done value) trace returned) : trace = [] := by
  cases executed
  rfl

theorem registered_response_has_source_admission (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory next : RegistrationInventory daemonPid) (group : ProcessGroupId) (token : RegistrationToken)
    (before after : world)
    (source : SessionServerOutput.CustodyResponse io descriptor inventory next (.register group) (.registered token) before after) :
    ∃ (registeredAt : world) (registered : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
      (sent : CustodyEffects.Checked (SendEffects.program descriptor (.registered token))),
      registered.val = .registered token next ∧
      io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
        before registered registeredAt ∧
      io.execute ((SendEffects.program descriptor (.registered token)).interpret SendEffects.invoke)
        registeredAt sent after ∧ sent.val = true := by
  obtain ⟨earlier, atSend, sent, executed, observed, sentIO, accepted⟩ := source
  have invoked := invokes_before_last _ earlier (.send descriptor (.registered token)) sent _ executed
  have sending := selects _ earlier (.send descriptor (.registered token))
    (CustodyEffects.Operation.Sends descriptor (.registered token)) ⟨rfl, rfl⟩ invoked
  obtain ⟨registered, admitted, admittedValue, exactTrace⟩ :=
    CustodyEffects.register_send_exact descriptor inventory group token earlier sending
  rw [exactTrace] at executed observed
  have same := register_continuation_returns descriptor inventory admitted next group token registered admittedValue _ executed
  rw [same]
  cases observed with
  | cons registeredIO done =>
    cases done
    exact ⟨atSend, registered, sent, admittedValue, registeredIO, sentIO, accepted⟩

theorem registered_response_owns_original_lease (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (descriptor : Fd)
    (inventory next : RegistrationInventory daemonPid) (group : ProcessGroupId) (token : RegistrationToken)
    (before after : world) (identity : Nat)
    (original : (kernel before).currentPid group.value = some identity)
    (owned : InventoryOwnership inventory (kernel before))
    (source : SessionServerOutput.CustodyResponse io descriptor inventory next (.register group) (.registered token) before after) :
    ∃ leader lease, names.groupOfLease lease = identity ∧
      next.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease (kernel after) leader lease ∧ InventoryOwnership next (kernel after) := by
  obtain ⟨registeredAt, registered, sent, accepted, registeredIO, sentIO, sentValue⟩ :=
    registered_response_has_source_admission io descriptor inventory next group token before after source
  obtain ⟨leader, actual, lease, selected, identityEq, lookup, live⟩ := RegistryLease.register_io_acquires_identity
    io names kernel native inventory next group token before registeredAt registered accepted registeredIO
  have actualEq := Option.some.inj (selected.symm.trans original)
  have nextOwned := register_success_preserves_inventory_ownership io names kernel native frames inventory next group token
    before registeredAt registered owned accepted registeredIO
  have retained : RetainsExcept [] (kernel registeredAt) (kernel after) := by
    intro held lease notClosed heldLive
    exact send_io_preserves_existing_lease io runtime kernel writes descriptor (.registered token) held lease registeredAt after
      sent heldLive sentIO
  exact ⟨leader, lease, identityEq.trans actualEq, lookup, retained leader lease (by simp) live,
    nextOwned.frame next _ _ retained⟩

theorem registered_frame_has_source_admission (io : MonadSemantics IO world) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (packet : SessionServerOutput.Packet)
    (group : ProcessGroupId) (token : RegistrationToken) (before after : world)
    (parsed : parseRequestBytes packet.frame = .ok (.register group))
    (response : packet.response = .registered token)
    (source : SessionServerOutput.FrameResponse io descriptor state next packet before after) :
    next.heartbeat = state.heartbeat ∧
      SessionServerOutput.CustodyResponse io descriptor state.registrations next.registrations
        (.register group) (.registered token) before after := by
  obtain ⟨α, operation, result, earlier, atResponse, executed, observed, responded, supplied⟩ := source
  simp only [ControlEffects.frame, parsed, ControlEffects.request] at executed
  cases earlier with
  | nil =>
    cases executed with
    | call finished =>
      cases observed
      obtain ⟨actual, nextInventory, accepted, custody⟩ := supplied
      simp only [accepted] at finished
      cases finished
      exact ⟨rfl, response ▸ custody⟩
  | cons event earlier =>
    cases executed with
    | call finished =>
      dsimp only at finished
      split at finished
      all_goals
        have empty := done_trace_empty _ _ _ finished
        have impossible := congrArg List.length empty
        simp at impossible

theorem registered_frame_owns_original_lease (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (packet : SessionServerOutput.Packet)
    (group : ProcessGroupId) (token : RegistrationToken) (before after : world) (identity : Nat)
    (original : (kernel before).currentPid group.value = some identity)
    (owned : InventoryOwnership state.registrations (kernel before))
    (parsed : parseRequestBytes packet.frame = .ok (.register group))
    (response : packet.response = .registered token)
    (source : SessionServerOutput.FrameResponse io descriptor state next packet before after) :
    ∃ leader lease, names.groupOfLease lease = identity ∧
      next.registrations.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease (kernel after) leader lease ∧ InventoryOwnership next.registrations (kernel after) := by
  exact registered_response_owns_original_lease io runtime names kernel native frames writes descriptor
    state.registrations next.registrations group token before after identity original owned
    (registered_frame_has_source_admission io descriptor state next packet group token before after parsed response source).2

theorem single_packet_source (io : MonadSemantics IO world) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (packet : SessionServerOutput.Packet) (before after : world)
    (source : SessionServerOutput.PacketHistory io descriptor state before [packet] next after) :
    SessionServerOutput.FrameResponse io descriptor state next packet before after := by
  cases source with
  | next frame remaining =>
    cases remaining
    exact frame

theorem received_registration_owns_original_lease (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (writes : WriteFrames io kernel) (descriptor : Fd)
    (state next : ControlEffects.Receive.State daemonPid) (packet : SessionServerOutput.Packet)
    (group : ProcessGroupId) (token : RegistrationToken) (readAt after : world) (identity : Nat)
    (original : (kernel readAt).currentPid group.value = some identity)
    (owned : InventoryOwnership state.control.registrations (kernel readAt))
    (parsed : parseRequestBytes packet.frame = .ok (.register group))
    (response : packet.response = .registered token)
    (source : SessionServerOutput.PacketHistory io descriptor state.control readAt [packet] next.control after) :
    ∃ leader lease, names.groupOfLease lease = identity ∧
      next.control.registrations.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease (kernel after) leader lease ∧ InventoryOwnership next.control.registrations (kernel after) := by
  exact registered_frame_owns_original_lease io runtime names kernel native frames writes descriptor
    state.control next.control packet group token readAt after identity original owned parsed response
    (single_packet_source io descriptor state.control next.control packet readAt after source)

end Process.RegistrationReturnSource
