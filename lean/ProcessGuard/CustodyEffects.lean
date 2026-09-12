module

public import ProcessGuard.GroupEffects
public import ProcessGuard.Replies

public section

/-! Actual supervisor custody dispatch, including the response write after each transition. -/

namespace ProcessGuard.CustodyEffects

open Process.Effect Posix

abbrev Checked (program : Program Op α) := { result : α // ∃ trace, Executes program trace result }

inductive Operation (daemonPid : UInt32) : Type → Type where
  | register (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId) :
      Operation daemonPid (Checked (AdmissionEffects.registerProgram inventory group))
  | abort (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) :
      Operation daemonPid (Checked (AdmissionEffects.abortProgram inventory token))
  | signal (inventory : RegistrationInventory daemonPid) (token : RegistrationToken)
      (signal : ManagedSignal) :
      Operation daemonPid (Checked (GroupEffects.signalProgram inventory token signal))
  | release (inventory : RegistrationInventory daemonPid) (token : RegistrationToken) :
      Operation daemonPid (Checked (GroupEffects.releaseProgram inventory token))
  | send (descriptor : Fd) (response : Response) :
      Operation daemonPid (Checked (SendEffects.program descriptor response))

def invoke : {α : Type} → Operation daemonPid α → IO α
  | _, .register inventory group => (AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke
  | _, .abort inventory token => (AdmissionEffects.abortProgram inventory token).interpret AdmissionEffects.invoke
  | _, .signal inventory token signal => (GroupEffects.signalProgram inventory token signal).interpret GroupEffects.invoke
  | _, .release inventory token => (GroupEffects.releaseProgram inventory token).interpret GroupEffects.invoke
  | _, .send descriptor response => (SendEffects.program descriptor response).interpret SendEffects.invoke

inductive Outcome (daemonPid : UInt32) where
  | continue (inventory : RegistrationInventory daemonPid)
  | fatal (inventory : RegistrationInventory daemonPid)

def respond (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (response : Response) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  .call (.send descriptor response) fun sent =>
    .done (if sent.val then .continue inventory else .fatal inventory)

def ownershipErrno : OwnershipError → Errno
  | .forbidden => Errno.permissionDenied
  | .registry .full => Errno.noSpace
  | .registry .notFound => Errno.notFound
  | .registry .duplicate => Errno.alreadyExists

def inventoryErrno : RegistrationInventoryError → Errno
  | .tokenExhausted => Errno.overflow
  | .ownership error => ownershipErrno error

def reject (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (error : Errno) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  respond descriptor inventory (.error error.toNat)

/-- PING remains in heartbeat control; this program handles only custody requests. -/
def program (descriptor : Fd) (inventory : RegistrationInventory daemonPid) :
    Request → Program (Operation daemonPid) (Outcome daemonPid)
  | .ping => .done (.fatal inventory)
  | .register group => .call (.register inventory group) fun result =>
      match result.val with
      | .registered token next => respond descriptor next (.registered token)
      | .rejected error => reject descriptor inventory error
      | .inventoryError error => reject descriptor inventory (inventoryErrno error)
  | .confirm token =>
      match AdmissionEffects.confirmProgram inventory token with
      | .confirmed next => respond descriptor next .ok
      | .rejected error => reject descriptor inventory error
      | .ownershipError error => reject descriptor inventory (ownershipErrno error)
  | .abort token => .call (.abort inventory token) fun result =>
      match result.val with
      | .aborted next => respond descriptor next .ok
      | .closeFailed next => .done (.fatal next)
      | .rejected error => reject descriptor inventory error
      | .ownershipError error => reject descriptor inventory (ownershipErrno error)
  | .signal token signal => .call (.signal inventory token signal) fun result =>
      match result.val with
      | .ok () => respond descriptor inventory .ok
      | .error error => reject descriptor inventory error
  | .release token => .call (.release inventory token) fun result =>
      match result.val with
      | .alive => respond descriptor inventory (.release true)
      | .released next => respond descriptor next (.release false)
      | .rejected error => reject descriptor inventory error
      | .ownershipError error => reject descriptor inventory (ownershipErrno error)
      | .closeFailed next => .done (.fatal next)

def Operation.Sends (descriptor : Fd) (response : Response) :
    {α : Type} → Operation daemonPid α → Prop
  | _, .send actualDescriptor actualResponse => actualDescriptor = descriptor ∧ actualResponse = response
  | _, _ => False

private theorem respond_sends (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response wanted : Response) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor wanted)
      (respond descriptor inventory response) trace) : response = wanted ∧ trace = [] := by
  cases invocation with
  | here same => exact ⟨same.2, rfl⟩
  | step remaining => cases remaining

/-- Even an attempted positive RELEASE response requires the actual retirement subtree. -/
theorem release_send_retires (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor (.release false))
      (program descriptor inventory (.release token)) trace) :
    ∃ next nativeTrace,
      Executes (GroupEffects.releaseProgram inventory token) nativeTrace (.released next) := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail result
    dsimp only at invocation
    generalize returned : result.val = outcome at invocation
    cases outcome with
    | alive =>
        have impossible := (respond_sends _ _ _ _ _ invocation).1
        cases impossible
    | released next =>
        refine ⟨next, ?_⟩
        simpa only [returned] using result.property
    | rejected error =>
        have impossible := (respond_sends _ _ _ _ _ invocation).1
        cases impossible
    | ownershipError error =>
        have impossible := (respond_sends _ _ _ _ _ invocation).1
        cases impossible
    | closeFailed next => cases invocation

theorem release_send_exact (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor (.release false))
      (program descriptor inventory (.release token)) trace) :
    ∃ (result : Checked (GroupEffects.releaseProgram inventory token))
      (next : RegistrationInventory daemonPid),
      result.val = .released next ∧ trace = [⟨_, .release inventory token, result⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail result
    dsimp only at invocation
    generalize returned : result.val = outcome at invocation
    cases outcome with
    | alive => cases (respond_sends _ _ _ _ _ invocation).1
    | released next =>
        obtain ⟨_, rfl⟩ := respond_sends _ _ _ _ _ invocation
        exact ⟨result, next, returned, rfl⟩
    | rejected error => cases (respond_sends _ _ _ _ _ invocation).1
    | ownershipError error => cases (respond_sends _ _ _ _ _ invocation).1
    | closeFailed next => cases invocation

theorem register_send_exact (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (group : ProcessGroupId) (token : RegistrationToken) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor (.registered token))
      (program descriptor inventory (.register group)) trace) :
    ∃ (result : Checked (AdmissionEffects.registerProgram inventory group))
      (next : RegistrationInventory daemonPid),
      result.val = .registered token next ∧ trace = [⟨_, .register inventory group, result⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail result
    dsimp only at invocation
    generalize returned : result.val = outcome at invocation
    cases outcome with
    | registered actual next =>
      obtain ⟨same, rfl⟩ := respond_sends _ _ _ _ _ invocation
      cases same
      exact ⟨result, next, returned, rfl⟩
    | rejected error => cases (respond_sends _ _ _ _ _ invocation).1
    | inventoryError error => cases (respond_sends _ _ _ _ _ invocation).1

theorem confirm_send_exact (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor .ok)
      (program descriptor inventory (.confirm token)) trace) :
    ∃ next, AdmissionEffects.confirmProgram inventory token = .confirmed next ∧ trace = [] := by
  simp only [program] at invocation
  split at invocation
  · rename_i next confirmed
    exact ⟨next, confirmed, (respond_sends _ _ _ _ _ invocation).2⟩
  · cases (respond_sends _ _ _ _ _ invocation).1
  · cases (respond_sends _ _ _ _ _ invocation).1

theorem abort_send_exact (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor .ok)
      (program descriptor inventory (.abort token)) trace) :
    ∃ (result : Checked (AdmissionEffects.abortProgram inventory token))
      (next : RegistrationInventory daemonPid),
      result.val = .aborted next ∧ trace = [⟨_, .abort inventory token, result⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail result
    dsimp only at invocation
    generalize returned : result.val = outcome at invocation
    cases outcome with
    | aborted next =>
      obtain ⟨_, rfl⟩ := respond_sends _ _ _ _ _ invocation
      exact ⟨result, next, returned, rfl⟩
    | rejected error => cases (respond_sends _ _ _ _ _ invocation).1
    | ownershipError error => cases (respond_sends _ _ _ _ _ invocation).1
    | closeFailed next => cases invocation

theorem signal_send_exact (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (token : RegistrationToken) (signal : ManagedSignal) (trace : List (Event (Operation daemonPid)))
    (invocation : InvokesWhere (Operation.Sends descriptor .ok)
      (program descriptor inventory (.signal token signal)) trace) :
    ∃ result : Checked (GroupEffects.signalProgram inventory token signal),
      result.val = .ok () ∧ trace = [⟨_, .signal inventory token signal, result⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail result
    dsimp only at invocation
    generalize returned : result.val = outcome at invocation
    cases outcome with
    | ok value =>
      cases value
      obtain ⟨_, rfl⟩ := respond_sends _ _ _ _ _ invocation
      exact ⟨result, returned, rfl⟩
    | error error => cases (respond_sends _ _ _ _ _ invocation).1

end ProcessGuard.CustodyEffects
