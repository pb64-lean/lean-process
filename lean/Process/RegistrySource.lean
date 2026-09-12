module

public import Process.Ownership
public import Process.ChannelEpoch
import all ProcessGuard.Registry
import all ProcessGuard.SupervisorInvariants
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects

public section

namespace Process.RegistrySource

open Process.Effect ProcessGuard ProcessGuard.Posix

def SameIdentity (left right : BoundProcessGroup) : Prop :=
  left.token = right.token ∧ left.processGroup = right.processGroup ∧ left.leaderHandle = right.leaderHandle

theorem SameIdentity.refl (entry : BoundProcessGroup) : SameIdentity entry entry := ⟨rfl, rfl, rfl⟩

theorem SameIdentity.trans (left middle right : BoundProcessGroup)
    (first : SameIdentity left middle) (last : SameIdentity middle right) : SameIdentity left right :=
  ⟨first.1.trans last.1, first.2.1.trans last.2.1, first.2.2.trans last.2.2⟩

inductive Forward : RegistrationInventory daemonPid → RegistrationInventory daemonPid → Prop where
  | same : Forward inventory inventory
  | register : inventory.register group descriptor = .ok (token, next) → Forward inventory next
  | confirm : inventory.confirm token = .ok next → Forward inventory next
  | remove : inventory.remove token = .ok (removed, next) → Forward inventory next
  | trans : Forward initial middle → Forward middle final → Forward initial final

private theorem registry_confirm_origin (registry next : GroupRegistry) (token : RegistrationToken)
    (entry : BoundProcessGroup) (success : registry.confirm token = .ok next)
    (member : entry ∈ next.values) : ∃ previous, previous ∈ registry.values ∧ SameIdentity previous entry := by
  unfold GroupRegistry.confirm at success
  split at success
  · cases success
    obtain ⟨previous, previousMember, same⟩ := List.mem_map.mp member
    cases same
    refine ⟨previous, previousMember, ?_⟩
    unfold GroupRegistry.confirmEntry
    split <;> exact ⟨rfl, rfl, rfl⟩
  · contradiction

private theorem confirm_origin (inventory next : RegistrationInventory daemonPid) (token : RegistrationToken)
    (entry : BoundProcessGroup) (success : inventory.confirm token = .ok next)
    (member : entry ∈ next.ownedGroups.registry.values) :
    ∃ previous, previous ∈ inventory.ownedGroups.registry.values ∧ SameIdentity previous entry := by
  unfold RegistrationInventory.confirm at success
  split at success
  · contradiction
  · rename_i groups confirmed
    cases success
    unfold OwnedGroups.confirm at confirmed
    split at confirmed
    · contradiction
    · rename_i registry confirmedRegistry
      cases confirmed
      exact registry_confirm_origin _ _ token entry confirmedRegistry member

private theorem remove_origin (inventory next : RegistrationInventory daemonPid) (token : RegistrationToken)
    (removed entry : BoundProcessGroup) (success : inventory.remove token = .ok (removed, next))
    (member : entry ∈ next.ownedGroups.registry.values) : entry ∈ inventory.ownedGroups.registry.values := by
  unfold RegistrationInventory.remove at success
  split at success
  · contradiction
  · rename_i removed groups removedGroups
    cases success
    unfold OwnedGroups.remove at removedGroups
    split at removedGroups
    · contradiction
    · rename_i removed registry removedRegistry
      cases removedGroups
      exact GroupRegistry.remove_mem _ _ token _ entry removedRegistry member

private theorem register_origin (inventory next : RegistrationInventory daemonPid) (group : ProcessGroupId)
    (descriptor : Fd) (token : RegistrationToken) (entry : BoundProcessGroup)
    (success : inventory.register group descriptor = .ok (token, next))
    (member : entry ∈ next.ownedGroups.registry.values)
    (older : entry.token.toNat < inventory.nextRegistrationToken) : entry ∈ inventory.ownedGroups.registry.values := by
  unfold RegistrationInventory.register at success
  split at success
  · contradiction
  · rename_i created creation
    dsimp only at success
    split at success
    · contradiction
    · rename_i groups added
      cases success
      rw [OwnedGroups.register_values _ _ _ added] at member
      rcases List.mem_append.mp member with previous | newest
      · exact previous
      · cases List.mem_singleton.mp newest
        have born := ProcessGuard.registrationToken_toNat_of_created _ _ creation
        change token.toNat < inventory.nextRegistrationToken at older
        omega

theorem Forward.frontier (initial final : RegistrationInventory daemonPid) (history : Forward initial final) :
    initial.nextRegistrationToken ≤ final.nextRegistrationToken := by
  induction history with
  | same => exact Nat.le_refl _
  | register registered =>
    have increment := RegistrationInventory.register_increments_frontier _ _ _ _ _ registered
    omega
  | confirm confirmed =>
    rw [RegistrationInventory.confirm_preserves_frontier _ _ _ confirmed]
    exact Nat.le_refl _
  | remove removed =>
    rw [RegistrationInventory.remove_preserves_frontier _ _ _ _ removed]
    exact Nat.le_refl _
  | trans first rest ihFirst ihRest => exact Nat.le_trans ihFirst ihRest

theorem Forward.cannot_register_retained_token (initial final next : RegistrationInventory daemonPid)
    (history : Forward initial final) (token : RegistrationToken) (entry : BoundProcessGroup)
    (retained : initial.findToken? token = some entry) (group : ProcessGroupId) (descriptor : Fd)
    (registered : final.register group descriptor = .ok (token, next)) : False := by
  have member : entry ∈ initial.ownedGroups.registry.values := List.mem_of_find?_eq_some retained
  have sameToken : entry.token = token := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) retained)
  have older := initial.retainedBelowFrontier entry member
  rw [sameToken] at older
  have advanced := history.frontier initial final
  have created := RegistrationInventory.register_uses_frontier final next group descriptor token registered
  omega

theorem Forward.old_entry_origin (initial final : RegistrationInventory daemonPid) (history : Forward initial final)
    (entry : BoundProcessGroup) (member : entry ∈ final.ownedGroups.registry.values)
    (older : entry.token.toNat < initial.nextRegistrationToken) :
    ∃ original, original ∈ initial.ownedGroups.registry.values ∧ SameIdentity original entry := by
  induction history generalizing entry with
  | same => exact ⟨entry, member, .refl entry⟩
  | register registered => exact ⟨entry, register_origin _ _ _ _ _ entry registered member older, .refl entry⟩
  | confirm confirmed => exact confirm_origin _ _ _ entry confirmed member
  | remove removed => exact ⟨entry, remove_origin _ _ _ _ entry removed member, .refl entry⟩
  | trans first rest ihFirst ihRest =>
    have later := first.frontier _ _
    obtain ⟨middle, middleMember, same⟩ := ihRest entry member (by omega)
    have olderMiddle : middle.token.toNat < _ := same.1 ▸ older
    obtain ⟨original, originalMember, previous⟩ := ihFirst middle middleMember olderMiddle
    exact ⟨original, originalMember, .trans _ _ _ previous same⟩

private theorem unique_token (entries : List BoundProcessGroup)
    (unique : entries.Pairwise (fun left right => left.token ≠ right.token))
    (left right : BoundProcessGroup) (leftMember : left ∈ entries) (rightMember : right ∈ entries)
    (same : left.token = right.token) : left = right := by
  induction unique with
  | nil => cases leftMember
  | @cons head tail different unique ih =>
    rcases List.mem_cons.mp leftMember with rfl | previousLeft
    · rcases List.mem_cons.mp rightMember with rfl | previousRight
      · rfl
      · exact False.elim (different right previousRight same)
    · rcases List.mem_cons.mp rightMember with rfl | previousRight
      · exact False.elim (different left previousLeft same.symm)
      · exact ih previousLeft previousRight

theorem Forward.retains_token_identity (initial final : RegistrationInventory daemonPid) (history : Forward initial final)
    (token : RegistrationToken) (original current : BoundProcessGroup)
    (registered : initial.findToken? token = some original)
    (retained : final.findToken? token = some current) : SameIdentity original current := by
  have originalMember : original ∈ initial.ownedGroups.registry.values := List.mem_of_find?_eq_some registered
  have currentMember : current ∈ final.ownedGroups.registry.values := List.mem_of_find?_eq_some retained
  have originalToken : original.token = token := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) registered)
  have currentToken : current.token = token := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) retained)
  have older := initial.retainedBelowFrontier original originalMember
  rw [originalToken, ← currentToken] at older
  obtain ⟨previous, previousMember, same⟩ := history.old_entry_origin _ _ current currentMember older
  have identical := unique_token initial.ownedGroups.registry.values
    initial.ownedGroups.registry.tokensUnique original previous originalMember previousMember
    (originalToken.trans (same.1.trans currentToken).symm)
  cases identical
  exact same

theorem Forward.retired_token_stays_absent (initial final : RegistrationInventory daemonPid) (history : Forward initial final)
    (token : RegistrationToken) (retired : initial.findToken? token = none)
    (older : token.toNat < initial.nextRegistrationToken) : final.findToken? token = none := by
  cases present : final.findToken? token with
  | none => rfl
  | some current =>
    have member : current ∈ final.ownedGroups.registry.values := List.mem_of_find?_eq_some present
    have currentToken : current.token = token := eq_of_beq (List.find?_some
      (p := fun entry : BoundProcessGroup => entry.token == token) present)
    obtain ⟨previous, previousMember, same⟩ := history.old_entry_origin _ _ current member (currentToken ▸ older)
    have absent := List.find?_eq_none.mp retired previous previousMember
    exact False.elim (absent (by simp [same.1, currentToken]))

def outcomeInventory : CustodyEffects.Outcome daemonPid → RegistrationInventory daemonPid
  | .continue inventory | .fatal inventory => inventory

private theorem respond_inventory (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response : Response) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (outcome : CustodyEffects.Outcome daemonPid)
    (execution : Executes (CustodyEffects.respond descriptor inventory response) trace outcome) :
    outcomeInventory outcome = inventory := by
  cases execution with
  | call finished =>
    dsimp only at finished
    split at finished <;> cases finished <;> rfl

theorem custody_advances_inventory (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (request : Request) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (outcome : CustodyEffects.Outcome daemonPid)
    (execution : Executes (CustodyEffects.program descriptor inventory request) trace outcome) :
    Forward inventory (outcomeInventory outcome) := by
  cases request with
  | ping => cases execution; exact .same
  | register group =>
    cases execution with
    | call finished =>
      rename_i tail result
      dsimp only at finished
      generalize returned : result.val = value at finished
      cases value with
      | registered token next =>
        obtain ⟨trace, executed⟩ := result.property
        rw [returned] at executed
        obtain ⟨descriptor, registered, traceEq⟩ := AdmissionEffects.register_success_acquires _ _ _ _ trace executed
        rw [respond_inventory _ _ _ _ _ finished]
        exact .register registered
      | rejected error => rw [respond_inventory _ _ _ _ _ finished]; exact .same
      | inventoryError error => rw [respond_inventory _ _ _ _ _ finished]; exact .same
  | confirm token =>
    simp only [CustodyEffects.program] at execution
    split at execution
    · rename_i next confirmed
      rw [respond_inventory _ _ _ _ _ execution]
      unfold AdmissionEffects.confirmProgram at confirmed
      split at confirmed
      · contradiction
      · split at confirmed
        · cases confirmed; exact .same
        · split at confirmed
          · contradiction
          · cases confirmed; exact .confirm (by assumption)
    · rw [respond_inventory _ _ _ _ _ execution]; exact .same
    · rw [respond_inventory _ _ _ _ _ execution]; exact .same
  | abort token =>
    cases execution with
    | call finished =>
      rename_i tail result
      dsimp only at finished
      generalize returned : result.val = value at finished
      cases value with
      | aborted next =>
        obtain ⟨trace, executed⟩ := result.property
        rw [returned] at executed
        obtain ⟨entry, lookup, phase, removed, traceEq⟩ := AdmissionEffects.abort_success_retires_tentative _ _ _ trace executed
        rw [respond_inventory _ _ _ _ _ finished]
        exact .remove removed
      | closeFailed next =>
        cases finished
        obtain ⟨trace, executed⟩ := result.property
        rw [returned] at executed
        unfold AdmissionEffects.abortProgram at executed
        split at executed
        · cases executed
        · split at executed
          · cases executed
          · split at executed
            · cases executed
            · cases executed with
              | call finished =>
                dsimp only at finished
                split at finished <;> cases finished
                exact .remove (by assumption)
      | rejected error => rw [respond_inventory _ _ _ _ _ finished]; exact .same
      | ownershipError error => rw [respond_inventory _ _ _ _ _ finished]; exact .same
  | signal token signal =>
    cases execution with
    | call finished =>
      dsimp only at finished
      split at finished
      all_goals rw [respond_inventory _ _ _ _ _ finished]; exact .same
  | release token =>
    cases execution with
    | call finished =>
      rename_i tail result
      dsimp only at finished
      generalize returned : result.val = value at finished
      cases value with
      | alive => rw [respond_inventory _ _ _ _ _ finished]; exact .same
      | released next =>
        obtain ⟨trace, executed⟩ := result.property
        rw [returned] at executed
        obtain ⟨entry, lookup, phase, removed, traceEq⟩ := GroupEffects.release_success_settles_exact_entry _ _ _ trace executed
        rw [respond_inventory _ _ _ _ _ finished]
        exact .remove removed
      | closeFailed next =>
        cases finished
        obtain ⟨trace, executed⟩ := result.property
        rw [returned] at executed
        unfold GroupEffects.releaseProgram at executed
        split at executed
        · cases executed
        · split at executed
          · cases executed
          · cases executed with
            | call finished =>
              rename_i tail probed
              cases probed with
              | error error => cases finished
              | ok alive =>
                cases alive with
                | true => cases finished
                | false =>
                  dsimp only at finished
                  split at finished
                  · cases finished
                  · cases finished with
                    | call finished =>
                      dsimp only at finished
                      split at finished <;> cases finished
                      exact .remove (by assumption)
      | rejected error => rw [respond_inventory _ _ _ _ _ finished]; exact .same
      | ownershipError error => rw [respond_inventory _ _ _ _ _ finished]; exact .same


theorem custody_io_advances_inventory (io : MonadSemantics IO world)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (before after : world)
    (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (execution : io.execute ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      before returned after) : Forward inventory (outcomeInventory returned.val) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (CustodyEffects.invoke operation) before result after)
    CustodyEffects.invoke (fun ran => ran) _ before after returned execution
  exact custody_advances_inventory descriptor inventory request trace returned.val executed

def controlInventory : ControlEffects.Outcome daemonPid → RegistrationInventory daemonPid
  | .continue state | .fatal state => state.registrations

private theorem control_respond_inventory (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid)
    (execution : Executes (ControlEffects.respond descriptor state response) trace outcome) :
    controlInventory outcome = state.registrations := by
  cases execution with
  | call finished =>
    dsimp only at finished
    split at finished <;> cases finished <;> rfl

private theorem request_advances (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (request : Request) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid)
    (execution : Executes (ControlEffects.request descriptor state request) trace outcome) :
    Forward state.registrations (controlInventory outcome) := by
  cases request
  case ping =>
    cases execution with
    | call finished =>
      dsimp only at finished
      split at finished
      · cases finished; exact .same
      · split at finished
        · cases finished; exact .same
        · cases finished with
          | call finished =>
            dsimp only at finished
            split at finished <;> cases finished <;> exact .same
  all_goals
    cases execution with
    | call finished =>
      rename_i tail result
      obtain ⟨trace, executed⟩ := result.property
      have forward := custody_advances_inventory _ _ _ trace result.val executed
      dsimp only at finished
      split at finished <;> cases finished <;> simpa only [outcomeInventory, controlInventory, *] using forward

theorem frame_advances_inventory (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid)
    (execution : Executes (ControlEffects.frame descriptor state bytes) trace outcome) :
    Forward state.registrations (controlInventory outcome) := by
  unfold ControlEffects.frame at execution
  split at execution
  · rw [control_respond_inventory _ _ _ _ _ execution]
    exact .same
  · exact request_advances _ _ _ _ _ execution

private theorem frames_step_advances (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (result : Sum (ControlEffects.Outcome daemonPid) (Nat × ControlEffects.State daemonPid))
    (execution : Executes ((ControlEffects.Frames.machine descriptor frames).step initial) trace result) :
    match result with
    | .inl outcome => Forward initial.2.registrations (controlInventory outcome)
    | .inr next => Forward initial.2.registrations next.2.registrations := by
  simp only [ControlEffects.Frames.machine] at execution
  split at execution
  · cases execution; exact .same
  · cases execution with
    | call finished =>
      rename_i bytes present tail returned
      obtain ⟨trace, executed⟩ := returned.property
      have forward := frame_advances_inventory _ _ _ trace returned.val executed
      dsimp only at finished
      split at finished <;> cases finished <;> simpa only [controlInventory, *] using forward

theorem frames_advance_inventory (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (outcome : ControlEffects.Outcome daemonPid)
    (execution : (ControlEffects.Frames.machine descriptor frames).Executes initial trace outcome) :
    Forward initial.2.registrations (controlInventory outcome) := by
  induction execution with
  | done finished => exact frames_step_advances _ _ _ _ _ finished
  | next finished remaining ih => exact .trans (frames_step_advances _ _ _ _ _ finished) ih

private theorem receive_advances (descriptor : Fd) (initial next : ControlEffects.Receive.State daemonPid)
    (trace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (execution : Executes (ControlEffects.Receive.program descriptor initial) trace (.consumed next)) :
    Forward initial.control.registrations next.control.registrations := by
  unfold ControlEffects.Receive.program at execution
  dsimp only at execution
  split at execution
  · cases execution with
    | call finished => cases finished
  · cases execution with
    | call finished =>
      rename_i tail result
      cases result with
      | error error =>
        dsimp only at finished
        split at finished <;> cases finished
        exact .same
      | ok bytes =>
        dsimp only at finished
        split at finished
        · cases finished
        · cases finished with
          | call finished =>
            rename_i tail returned
            obtain ⟨trace, executed⟩ := returned.property
            have forward := frames_advance_inventory _ _ _ trace returned.val executed
            dsimp only at finished
            split at finished
            · cases finished
            · split at finished
              · cases finished
                simpa only [controlInventory, *] using forward
              · cases finished with | call finished => cases finished
              · cases finished with | call finished => cases finished

theorem input_history_advances_inventory (io : MonadSemantics IO world) (descriptor : Fd)
    (quiet : world → world → Prop) (initial next : ControlEffects.Receive.State daemonPid)
    (before after : world)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial before next after) :
    Forward initial.control.registrations next.control.registrations := by
  induction history with
  | initial => exact .same
  | consumed returned previous executed success ih =>
    obtain ⟨trace, followed⟩ := returned.property
    rw [success] at followed
    exact .trans ih (receive_advances descriptor _ _ trace followed)
  | ambient previous activity ih => exact ih

end Process.RegistrySource
