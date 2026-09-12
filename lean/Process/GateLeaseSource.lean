module

public import Process.CommittedReleaseSource
public import Process.RootGateSource
import all Process.RegistryLease
import all Process.RegistrySource
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects
import all Process.Guard.Client

public section

namespace Process.GateLeaseSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

theorem register_reply_exact (group : ProcessGroupId) (token : RegistrationToken) (response : Response)
    (accepted : Guard.Client.Client.checkReply (.register group) response.reply = .ok (.registered token)) :
    response = .registered token := by
  cases response <;> simp_all [Guard.Client.Client.checkReply, Response.reply, pure, Except.pure]

theorem confirm_reply_exact (token : RegistrationToken) (response : Response)
    (accepted : Guard.Client.Client.checkReply (.confirm token) response.reply = .ok .acknowledged) :
    response = .ok := by
  cases response <;> simp_all [Guard.Client.Client.checkReply, Response.reply, pure, Except.pure]

structure Admission (io : MonadSemantics IO world) (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (before after : world) where
  next : RegistrationInventory daemonPid
  returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group)
  accepted : returned.val = .registered token next
  executed : io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
    before returned after

theorem writer_register_has_admission (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory command before)
    (group : ProcessGroupId) (token : RegistrationToken) (requested : command = .register group)
    (accepted : Guard.Client.Client.checkReply (.register group) writer.response.reply = .ok (.registered token)) :
    ∃ admission : Admission io inventory group token before writer.readyAt,
      writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩] := by
  cases requested
  have response := register_reply_exact group token writer.response accepted
  have invoked := writer.responding
  rw [response] at invoked
  obtain ⟨returned, next, success, same⟩ := CustodyEffects.register_send_exact descriptor inventory group token writer.custodyTrace invoked
  have observed := writer.executed
  rw [same] at observed
  cases observed with
  | cons registered done =>
    cases done
    exact ⟨⟨next, returned, success, registered⟩, same⟩

theorem writer_register_acquires_original_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory command before)
    (group : ProcessGroupId) (token : RegistrationToken) (requested : command = .register group)
    (accepted : Guard.Client.Client.checkReply (.register group) writer.response.reply = .ok (.registered token))
    (identity : Nat) (original : (kernel before).currentPid group.value = some identity) :
    ∃ (admission : Admission io inventory group token before writer.readyAt) (leader : Fd) (lease : Nat),
      writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩] ∧
      names.groupOfLease lease = identity ∧
      admission.next.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease (kernel writer.readyAt) leader lease := by
  obtain ⟨admission, trace⟩ := writer_register_has_admission io descriptor inventory command before writer group token requested accepted
  obtain ⟨leader, actual, lease, selected, related, registered, live⟩ := RegistryLease.register_io_acquires_identity
    io names kernel native inventory admission.next group token before writer.readyAt admission.returned admission.accepted admission.executed
  have same := Option.some.inj (selected.symm.trans original)
  exact ⟨admission, leader, lease, trace, related.trans same, registered, live⟩

theorem writer_register_owns_original_lease (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory command before)
    (group : ProcessGroupId) (token : RegistrationToken) (requested : command = .register group)
    (accepted : Guard.Client.Client.checkReply (.register group) writer.response.reply = .ok (.registered token))
    (identity : Nat) (original : (kernel before).currentPid group.value = some identity)
    (owned : InventoryOwnership inventory (kernel before)) :
    ∃ (admission : Admission io inventory group token before writer.readyAt) (leader : Fd) (lease : Nat),
      writer.custodyTrace = [⟨_, .register inventory group, admission.returned⟩] ∧
      names.groupOfLease lease = identity ∧
      admission.next.findToken? token = some ⟨token, group, leader, .tentative⟩ ∧
      LiveLease (kernel writer.readyAt) leader lease ∧ InventoryOwnership admission.next (kernel writer.readyAt) := by
  obtain ⟨admission, leader, lease, trace, identityEq, registered, live⟩ := writer_register_acquires_original_lease
    io names kernel native descriptor inventory command before writer group token requested accepted identity original
  have owned := register_success_preserves_inventory_ownership io names kernel native frames inventory admission.next group token
    before writer.readyAt admission.returned owned admission.accepted admission.executed
  exact ⟨admission, leader, lease, trace, identityEq, registered, live, owned⟩

theorem writer_confirm_has_authority (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (command : Request) (before : world)
    (writer : SessionWriteCommit.Writer io descriptor inventory command before)
    (token : RegistrationToken) (requested : command = .confirm token)
    (accepted : Guard.Client.Client.checkReply (.confirm token) writer.response.reply = .ok .acknowledged) :
    writer.readyAt = before ∧ ∃ (next : RegistrationInventory daemonPid) (entry : BoundProcessGroup),
      AdmissionEffects.confirmProgram inventory token = .confirmed next ∧
      inventory.findToken? token = some entry ∧ next.findToken? token = some { entry with phase := .confirmed } := by
  cases requested
  have response := confirm_reply_exact token writer.response accepted
  have invoked := writer.responding
  rw [response] at invoked
  obtain ⟨next, confirmed, same⟩ := CustodyEffects.confirm_send_exact descriptor inventory token writer.custodyTrace invoked
  have observed := writer.executed
  rw [same] at observed
  have worlds : writer.readyAt = before := by
    generalize finalEq : writer.readyAt = final at observed ⊢
    cases observed
    rfl
  obtain ⟨entry, registered, marked⟩ := AdmissionEffects.confirm_success_exact inventory next token confirmed
  exact ⟨worlds, next, entry, confirmed, registered, marked⟩

end Process.GateLeaseSource
