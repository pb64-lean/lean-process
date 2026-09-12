module

public import Process.RegistryRetention
import all Process.RegistryRetention
import all Process.RegistrySource
import all ProcessGuard.Registry
import all ProcessGuard.SupervisorInvariants
import all ProcessGuard.GroupEffects
import all ProcessGuard.CustodyEffects

public section

namespace Process.RegistryLease

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

def Retains (initial final : RegistrationInventory daemonPid) (before after : KernelState) : Prop :=
  ∀ (token : RegistrationToken) (original current : BoundProcessGroup) (lease : Nat),
    initial.findToken? token = some original → final.findToken? token = some current →
    LiveLease before original.leaderHandle lease → LiveLease after original.leaderHandle lease

theorem Retains.refl (inventory : RegistrationInventory daemonPid) (state : KernelState) :
    Retains inventory inventory state state := by
  intro token original current lease registered present live
  exact live

theorem retained_middle (initial middle final : RegistrationInventory daemonPid)
    (first : RegistrySource.Forward initial middle) (rest : RegistrySource.Forward middle final)
    (token : RegistrationToken) (original current : BoundProcessGroup)
    (registered : initial.findToken? token = some original) (present : final.findToken? token = some current) :
    ∃ entry, middle.findToken? token = some entry := by
  cases found : middle.findToken? token with
  | some entry => exact ⟨entry, rfl⟩
  | none =>
    have member : original ∈ initial.ownedGroups.registry.values := List.mem_of_find?_eq_some registered
    have same : original.token = token := eq_of_beq (List.find?_some
      (p := fun entry : BoundProcessGroup => entry.token == token) registered)
    have older := initial.retainedBelowFrontier original member
    have frontier := first.frontier _ _
    have gone := rest.retired_token_stays_absent _ _ token found (by rw [same] at older; omega)
    rw [present] at gone
    cases gone

theorem Retains.trans (initial middle final : RegistrationInventory daemonPid) (before between after : KernelState)
    (first : RegistrySource.Forward initial middle) (rest : RegistrySource.Forward middle final)
    (left : Retains initial middle before between) (right : Retains middle final between after) :
    Retains initial final before after := by
  intro token original current lease registered present live
  obtain ⟨entry, found⟩ := retained_middle initial middle final first rest token original current registered present
  have same := first.retains_token_identity initial middle token original entry registered found
  have liveMiddle := left token original entry lease registered found live
  rw [same.2.2] at liveMiddle ⊢
  exact right token entry current lease found present liveMiddle

private theorem removed_other_descriptor (inventory next : RegistrationInventory daemonPid) (state : KernelState)
    (token watched : RegistrationToken) (original retained removed : BoundProcessGroup)
    (owned : InventoryOwnership inventory state)
    (registered : inventory.findToken? watched = some original) (present : next.findToken? watched = some retained)
    (removal : inventory.remove token = .ok (removed, next)) : original.leaderHandle ≠ removed.leaderHandle := by
  intro sameFd
  have selected := inventory.remove_returns_lookup next token removed removal
  have sameToken := owned.distinct original removed (List.mem_of_find?_eq_some registered)
    (List.mem_of_find?_eq_some selected) sameFd
  have originalToken := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == watched) registered)
  have removedToken := eq_of_beq (List.find?_some
    (p := fun entry : BoundProcessGroup => entry.token == token) selected)
  have same : watched = token := originalToken.symm.trans (sameToken.trans removedToken)
  have gone := inventory.remove_token_absent next token removed removal
  rw [same, gone] at present
  cases present

theorem abort_io_retains (io : MonadSemantics IO world) (kernel : world → KernelState)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (before after : world) (returned : CustodyEffects.Checked (AdmissionEffects.abortProgram inventory token))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((AdmissionEffects.abortProgram inventory token).interpret AdmissionEffects.invoke)
      before returned after) :
    Retains inventory ((abortRemaining returned.val).getD inventory) (kernel before) (kernel after) := by
  intro watched original retained lease registered present live
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => io.execute (AdmissionEffects.invoke operation) first result last)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  cases changed : abortRemaining returned.val with
  | none =>
    have empty := abort_unchanged_is_pure inventory token trace returned.val followed changed
    rw [empty] at observed
    cases observed
    exact live
  | some next =>
    simp only [changed, Option.getD_some] at present
    obtain ⟨removed, removal⟩ := abort_removes_if_changed inventory next token trace returned.val followed changed
    have different := removed_other_descriptor inventory next (kernel before) token watched original retained removed
      owned registered present removal
    apply abort_io_preserves_other_lease io kernel frames inventory token original.leaderHandle lease
      before after returned live ?_ execution
    intro entry found
    have selected := inventory.remove_returns_lookup next token removed removal
    rw [found] at selected
    cases Option.some.inj selected
    exact different

theorem release_io_retains (io : MonadSemantics IO world) (names : KernelNames) (kernel : world → KernelState)
    (native : ProjectedNativeBoundary names io kernel) (frames : NativeFrames io kernel)
    (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) (before after : world)
    (returned : CustodyEffects.Checked (GroupEffects.releaseProgram inventory token))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((GroupEffects.releaseProgram inventory token).interpret GroupEffects.invoke)
      before returned after) :
    Retains inventory ((releaseRemaining returned.val).getD inventory) (kernel before) (kernel after) := by
  intro watched original retained lease registered present live
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => io.execute (GroupEffects.invoke operation) first result last)
    GroupEffects.invoke (fun ran => ran) _ before after returned execution
  cases changed : releaseRemaining returned.val with
  | none =>
    exact nonclosing_observations_preserve io names kernel native frames original.leaderHandle lease
      before after trace observed (release_unchanged_does_not_close inventory token trace returned.val followed changed) live
  | some next =>
    simp only [changed, Option.getD_some] at present
    obtain ⟨removed, removal⟩ := release_removes_if_changed inventory next token trace returned.val followed changed
    have different := removed_other_descriptor inventory next (kernel before) token watched original retained removed
      owned registered present removal
    apply release_io_preserves_other_lease io names kernel native frames inventory token original.leaderHandle lease
      before after returned live ?_ execution
    intro entry found
    have selected := inventory.remove_returns_lookup next token removed removal
    rw [found] at selected
    cases Option.some.inj selected
    exact different

theorem Retains.of_frame (initial final : RegistrationInventory daemonPid) (before after : KernelState)
    (frame : RetainsExcept [] before after) : Retains initial final before after := by
  intro token original current lease registered present live
  exact frame original.leaderHandle lease (by simp) live

theorem signal_io_retains_leases (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (kind : ManagedSignal) (before after : world)
    (returned : CustodyEffects.Checked (GroupEffects.signalProgram inventory token kind))
    (execution : io.execute ((GroupEffects.signalProgram inventory token kind).interpret GroupEffects.invoke)
      before returned after) : RetainsExcept [] (kernel before) (kernel after) := by
  intro held lease allowed live
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (GroupEffects.invoke operation) before result after)
    GroupEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed
  clear resultEq returned
  unfold GroupEffects.signalProgram at executed
  split at executed
  · cases executed; cases observed; exact live
  · rename_i candidate entry lookup
    split at executed
    · cases executed; cases observed; exact live
    · cases executed with
      | call finished =>
        rename_i phase confirmed tail result
        cases observed with
        | cons sent rest =>
          have retained := signal_io_preserves_existing_lease io names kernel native frames entry.leaderHandle held lease
            _ _ _ result live sent
          cases result with
          | ok ignored => cases finished; cases rest; exact retained
          | error error =>
            dsimp only at finished
            split at finished <;> cases finished <;> cases rest <;> exact retained

private theorem respond_retains (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (kernel : world → KernelState) (writes : WriteFrames io kernel)
    (descriptor : Fd) (initial inventory : RegistrationInventory daemonPid) (response : Response)
    (started before after : world) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (outcome : CustodyEffects.Outcome daemonPid)
    (prior : Retains initial inventory (kernel started) (kernel before))
    (executed : Executes (CustodyEffects.respond descriptor inventory response) trace outcome)
    (observed : Observes (fun before operation result after =>
      io.execute (CustodyEffects.invoke operation) before result after) before trace after) :
    Retains initial (RegistrySource.outcomeInventory outcome) (kernel started) (kernel after) := by
  cases executed with
  | call finished =>
    obtain ⟨rfl, rfl⟩ := executes_done_iff.mp finished
    cases observed with
    | cons sent rest =>
      cases rest
      have retained : ∀ token original current lease,
          initial.findToken? token = some original → inventory.findToken? token = some current →
          LiveLease (kernel started) original.leaderHandle lease → LiveLease (kernel after) original.leaderHandle lease := by
        intro token original current lease registered present live
        exact send_io_preserves_existing_lease io runtime kernel writes descriptor response original.leaderHandle lease
          _ _ _ (prior token original current lease registered present live) sent
      split <;> exact retained

theorem custody_io_retains (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (names : KernelNames) (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (frames : NativeFrames io kernel) (writes : WriteFrames io kernel)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (before after : world) (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (owned : InventoryOwnership inventory (kernel before))
    (execution : io.execute ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      before returned after) :
    Retains inventory (RegistrySource.outcomeInventory returned.val) (kernel before) (kernel after) := by
  obtain ⟨trace, executed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (CustodyEffects.invoke operation) before result after)
    CustodyEffects.invoke (fun ran => ran) _ before after returned execution
  clear execution
  generalize resultEq : returned.val = outcome at executed ⊢
  clear resultEq returned
  cases request with
  | ping => cases executed; cases observed; exact .refl _ _
  | register group =>
    cases executed with
    | call finished =>
      rename_i tail registered
      cases observed with
      | cons registering rest =>
        rename_i registeredAt
        have retained : RetainsExcept [] (kernel before) (kernel registeredAt) := by
          intro held lease allowed live
          exact register_io_preserves_existing_lease io names kernel native frames inventory group held lease
            _ _ registered live registering
        dsimp only at finished
        generalize changed : registered.val = result at finished
        cases result
        all_goals
          exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _
            (.of_frame _ _ _ _ retained) finished rest
  | confirm token =>
    simp only [CustodyEffects.program] at executed
    split at executed
    all_goals
      exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _
        (by intro watched original current lease registered present live; exact live) executed observed
  | abort token =>
    cases executed with
    | call finished =>
      rename_i tail aborted
      cases observed with
      | cons aborting rest =>
        have retained := abort_io_retains io kernel frames inventory token _ _ aborted owned aborting
        dsimp only at finished
        generalize changed : aborted.val = result at finished retained
        cases result with
        | closeFailed next => cases finished; cases rest; exact retained
        | aborted next => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
        | rejected error => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
        | ownershipError error => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
  | signal token kind =>
    cases executed with
    | call finished =>
      cases observed with
      | cons signaling rest =>
        have retained := signal_io_retains_leases io names kernel native frames inventory token kind _ _ _ signaling
        dsimp only at finished
        split at finished
        all_goals
          exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _
            (.of_frame _ _ _ _ retained) finished rest
  | release token =>
    cases executed with
    | call finished =>
      rename_i tail released
      cases observed with
      | cons releasing rest =>
        have retained := release_io_retains io names kernel native frames inventory token _ _ released owned releasing
        dsimp only at finished
        generalize changed : released.val = result at finished retained
        cases result with
        | closeFailed next => cases finished; cases rest; exact retained
        | alive => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
        | released next => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
        | rejected error => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest
        | ownershipError error => exact respond_retains io runtime kernel writes _ _ _ _ _ _ _ _ _ retained finished rest

theorem register_io_acquires_identity (io : MonadSemantics IO world) (names : KernelNames)
    (kernel : world → KernelState) (native : ProjectedNativeBoundary names io kernel)
    (inventory next : RegistrationInventory daemonPid) (group : ProcessGroupId) (token : RegistrationToken)
    (before after : world) (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (success : returned.val = .registered token next)
    (execution : io.execute ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke)
      before returned after) :
    ∃ (descriptor : Fd) (identity lease : Nat),
      (kernel before).currentPid group.value = some identity ∧ names.groupOfLease lease = identity ∧
      next.findToken? token = some ⟨token, group, descriptor, .tentative⟩ ∧
      LiveLease (kernel after) descriptor lease := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (AdmissionEffects.invoke operation) before result after)
    AdmissionEffects.invoke (fun ran => ran) _ before after returned execution
  rw [success] at followed
  obtain ⟨descriptor, registered, exactTrace⟩ := AdmissionEffects.register_success_acquires inventory next group token trace followed
  rw [exactTrace] at observed
  cases observed with
  | cons opened rest =>
    cases rest
    obtain ⟨identity, lease, selected, related, live⟩ := open_io_creates_live_lease io names kernel native
      group.value descriptor before after opened
    exact ⟨descriptor, identity, lease, selected, related,
      inventory.register_exact_entry next group descriptor token registered, live⟩

theorem signal_uses_retained_identity (initial current : RegistrationInventory daemonPid)
    (before after : KernelState) (forward : RegistrySource.Forward initial current)
    (retains : Retains initial current before after)
    (token : RegistrationToken) (original entry : BoundProcessGroup) (lease : Nat)
    (registered : initial.findToken? token = some original) (live : LiveLease before original.leaderHandle lease)
    (kind actualKind : ManagedSignal) (trace : List (Event GroupEffects.Operation))
    (invoked : Invokes (GroupEffects.signalProgram current token kind) trace (.signal entry actualKind)) :
    entry.phase = .confirmed ∧ actualKind = kind ∧ RegistrySource.SameIdentity original entry ∧
      LiveLease after entry.leaderHandle lease ∧ trace = [] := by
  obtain ⟨present, phase, exactKind, empty⟩ := GroupEffects.signal_invocation_authorized current token kind trace entry actualKind invoked
  have same := forward.retains_token_identity initial current token original entry registered present
  have retained := retains token original entry lease registered present live
  rw [same.2.2] at retained
  exact ⟨phase, exactKind, same, retained, empty⟩

end Process.RegistryLease
