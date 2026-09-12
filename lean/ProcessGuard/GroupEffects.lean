module

public import Process.Effect
public import ProcessGuard.SupervisorInvariants
public import ProcessGuard.Posix

public section

/-!
The supervisor's executable, pidfd-only SIGNAL and RELEASE decision trees.
Operations carry the retained entry, not a fresh lookup by numeric process ID.
The interpretation boundary is one signal-zero probe, one signal, or one close.
Linux's meaning of those native outcomes is separate from these control proofs.
-/

namespace ProcessGuard.GroupEffects

open Process.Effect Posix

inductive Operation : Type → Type where
  | signal (entry : BoundProcessGroup) (signal : ManagedSignal) :
      Operation (SysResult Unit)
  | probe (entry : BoundProcessGroup) : Operation (SysResult Bool)
  | close (entry : BoundProcessGroup) : Operation (SysResult Unit)

/-- The production adapter never converts a pidfd operation to `kill(pgid)`. -/
def invoke : {α : Type} → Operation α → IO α
  | _, .signal entry signal => Posix.signalPidfdGroup entry.leaderHandle
      (match signal with | .term => .term | .kill => .kill)
  | _, .probe entry => Posix.pidfdGroupIsAlive entry.leaderHandle
  | _, .close entry => Posix.close entry.leaderHandle

def signalProgram (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (signal : ManagedSignal) :
    Program Operation (SysResult Unit) :=
  match inventory.findToken? token with
  | none => .done (.error Errno.notFound)
  | some entry =>
      match entry.phase with
      | .tentative => .done (.error Errno.permissionDenied)
      | .confirmed => .call (.signal entry signal) fun result =>
          .done (match result with
            | .ok () => .ok ()
            | .error error =>
                if error == Errno.noSuchProcess then .ok () else .error error)

/-- Every actual signal invocation uses the exact confirmed registry entry. -/
theorem signal_invocation_authorized
    (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (signal : ManagedSignal)
    (trace : List (Event Operation)) (entry : BoundProcessGroup)
    (actualSignal : ManagedSignal)
    (invocation : Invokes (signalProgram inventory token signal) trace
      (.signal entry actualSignal)) :
    inventory.findToken? token = some entry ∧ entry.phase = .confirmed ∧
      actualSignal = signal ∧ trace = [] := by
  unfold signalProgram at invocation
  split at invocation
  · cases invocation
  · rename_i found candidate lookup
    split at invocation
    · cases invocation
    · rename_i phase
      cases invocation with
      | here => exact ⟨lookup, phase, rfl, rfl⟩
      | step remaining => cases remaining

inductive ReleaseResult (daemonPid : UInt32) where
  | alive
  | released (inventory : RegistrationInventory daemonPid)
  | rejected (error : Errno)
  | ownershipError (error : OwnershipError)
  | closeFailed (inventory : RegistrationInventory daemonPid)

def releaseProgram (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) : Program Operation (ReleaseResult daemonPid) :=
  match inventory.findToken? token with
  | none => .done (.rejected Errno.notFound)
  | some entry =>
      match entry.phase with
      | .tentative => .done (.rejected Errno.permissionDenied)
      | .confirmed => .call (.probe entry) fun result =>
          match result with
          | .error error => .done (.rejected error)
          | .ok true => .done .alive
          | .ok false =>
              match inventory.remove token with
              | .error error => .done (.ownershipError error)
              | .ok (removed, remaining) => .call (.close removed) fun result =>
                  .done (match result with
                    | .ok () => .released remaining
                    | .error _ => .closeFailed remaining)

/-- Publication of RELEASE success follows absence, removal, and successful close. -/
theorem release_success_settles_exact_entry
    (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event Operation))
    (execution : Executes (releaseProgram inventory token) trace (.released remaining)) :
    ∃ entry,
      inventory.findToken? token = some entry ∧ entry.phase = .confirmed ∧
      inventory.remove token = .ok (entry, remaining) ∧
      trace = [⟨_, .probe entry, .ok false⟩, ⟨_, .close entry, .ok ()⟩] := by
  unfold releaseProgram at execution
  split at execution
  · cases execution
  · rename_i found entry lookup
    split at execution
    · cases execution
    · rename_i phase
      cases execution with
      | call execution =>
        rename_i tail result
        cases result with
        | error error => cases execution
        | ok alive =>
          cases alive with
          | true => cases execution
          | false =>
            split at execution
            · cases execution
            · rename_i pair removed rest removal
              cases execution with
              | call execution =>
                rename_i tail closed
                cases closed with
                | error error => cases execution
                | ok value =>
                  cases value
                  cases execution
                  have same := inventory.remove_returns_lookup _ _ _ removal
                  rw [lookup] at same
                  cases Option.some.inj same
                  exact ⟨entry, lookup, phase, removal, rfl⟩

/-- Even a failing/hanging close is preceded by exact absence and token removal. -/
def Operation.Closes (entry : BoundProcessGroup) : {α : Type} → Operation α → Prop
  | _, .close actual => actual = entry
  | _, _ => False

theorem release_close_requires_absence
    (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
    (trace : List (Event Operation)) (entry : BoundProcessGroup)
    (invocation : InvokesWhere (Operation.Closes entry)
      (releaseProgram inventory token) trace) :
    ∃ remaining, inventory.findToken? token = some entry ∧
      entry.phase = .confirmed ∧ inventory.remove token = .ok (entry, remaining) ∧
      trace = [⟨_, .probe entry, .ok false⟩] := by
  unfold releaseProgram at invocation
  split at invocation
  · cases invocation
  · rename_i found candidate lookup
    split at invocation
    · cases invocation
    · rename_i phase
      cases invocation with
      | here impossible => cases impossible
      | step invocation =>
        rename_i tail result
        cases result with
        | error error => cases invocation
        | ok alive =>
          cases alive with
          | true => cases invocation
          | false =>
            split at invocation
            · cases invocation
            · rename_i pair removed remaining removal
              have same := inventory.remove_returns_lookup _ _ _ removal
              rw [lookup] at same
              cases Option.some.inj same
              cases invocation with
              | here same =>
                change candidate = entry at same
                subst entry
                exact ⟨remaining, lookup, phase, removal, rfl⟩
              | step invocation => cases invocation

end ProcessGuard.GroupEffects

namespace ProcessGuard.AdmissionEffects

open Process.Effect Posix

inductive Operation : Type → Type where
  | open (group : ProcessGroupId) : Operation (SysResult Fd)
  | close (descriptor : Fd) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .open group => Posix.openProcessGroupLeader group.value
  | _, .close descriptor => Posix.close descriptor

inductive RegisterResult (daemonPid : UInt32) where
  | registered (token : RegistrationToken) (inventory : RegistrationInventory daemonPid)
  | rejected (error : Errno)
  | inventoryError (error : RegistrationInventoryError)

/-- The exact REGISTER acquisition tree used before the supervisor writes its reply. -/
def registerProgram (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId) :
    Program Operation (RegisterResult daemonPid) :=
  if inventory.isForbidden group then .done (.rejected Errno.permissionDenied)
  else if inventory.containsGroup group then .done (.rejected Errno.alreadyExists)
  else match inventory.nextToken? with
    | none => .done (.rejected Errno.overflow)
    | some _ => .call (.open group) fun result =>
        match result with
        | .error error => .done (.rejected error)
        | .ok descriptor =>
            match inventory.register group descriptor with
            | .error error => .call (.close descriptor) fun _ => .done (.inventoryError error)
            | .ok (token, next) => .done (.registered token next)

theorem register_success_acquires (inventory next : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (trace : List (Event Operation))
    (execution : Executes (registerProgram inventory group) trace (.registered token next)) :
    ∃ descriptor, inventory.register group descriptor = .ok (token, next) ∧
      trace = [⟨_, .open group, .ok descriptor⟩] := by
  unfold registerProgram at execution
  split at execution
  · cases execution
  · split at execution
    · cases execution
    · split at execution
      · cases execution
      · cases execution with
        | call execution =>
          rename_i tail result
          cases result with
          | error error => cases execution
          | ok descriptor =>
            dsimp only at execution
            split at execution
            · cases execution with | call execution => cases execution
            · rename_i pair actual remaining registered
              cases execution
              exact ⟨descriptor, registered, rfl⟩

inductive ConfirmResult (daemonPid : UInt32) where
  | confirmed (inventory : RegistrationInventory daemonPid)
  | rejected (error : Errno)
  | ownershipError (error : OwnershipError)

def confirmProgram (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) :
    ConfirmResult daemonPid :=
  match inventory.findToken? token with
  | none => .rejected Errno.notFound
  | some entry =>
      match entry.phase with
      | .confirmed => .confirmed inventory
      | .tentative =>
          match inventory.confirm token with
          | .error error => .ownershipError error
          | .ok remaining => .confirmed remaining

theorem confirm_success_exact (inventory next : RegistrationInventory daemonPid)
    (token : RegistrationToken) (success : confirmProgram inventory token = .confirmed next) :
    ∃ entry, inventory.findToken? token = some entry ∧
      next.findToken? token = some { entry with phase := .confirmed } := by
  unfold confirmProgram at success
  split at success
  · contradiction
  · rename_i found entry lookup
    split at success
    · rename_i phase
      cases success
      refine ⟨entry, lookup, ?_⟩
      cases entry
      cases phase
      exact lookup
    · split at success
      · contradiction
      · rename_i remaining changed
        cases success
        exact ⟨entry, lookup, inventory.confirm_exact_entry next token entry lookup changed⟩

inductive AbortResult (daemonPid : UInt32) where
  | aborted (inventory : RegistrationInventory daemonPid)
  | rejected (error : Errno)
  | ownershipError (error : OwnershipError)
  | closeFailed (inventory : RegistrationInventory daemonPid)

def abortProgram (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) :
    Program Operation (AbortResult daemonPid) :=
  match inventory.findToken? token with
  | none => .done (.rejected Errno.notFound)
  | some entry =>
      match entry.phase with
      | .confirmed => .done (.rejected Errno.permissionDenied)
      | .tentative =>
          match inventory.remove token with
          | .error error => .done (.ownershipError error)
          | .ok (removed, remaining) => .call (.close removed.leaderHandle) fun result =>
              .done (match result with
                | .ok () => .aborted remaining
                | .error _ => .closeFailed remaining)

theorem abort_success_retires_tentative (inventory remaining : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event Operation))
    (execution : Executes (abortProgram inventory token) trace (.aborted remaining)) :
    ∃ entry, inventory.findToken? token = some entry ∧ entry.phase = .tentative ∧
      inventory.remove token = .ok (entry, remaining) ∧
      trace = [⟨_, .close entry.leaderHandle, .ok ()⟩] := by
  unfold abortProgram at execution
  split at execution
  · cases execution
  · rename_i found entry lookup
    split at execution
    · cases execution
    · rename_i phase
      split at execution
      · cases execution
      · rename_i pair removed rest removal
        cases execution with
        | call execution =>
          rename_i tail closed
          cases closed with
          | error error => cases execution
          | ok value =>
            cases value
            cases execution
            have same := inventory.remove_returns_lookup _ _ _ removal
            rw [lookup] at same
            cases Option.some.inj same
            exact ⟨entry, lookup, phase, removal, rfl⟩

end ProcessGuard.AdmissionEffects
