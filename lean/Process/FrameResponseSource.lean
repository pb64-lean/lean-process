module

public import ProcessGuard.ControlEffects
import all ProcessGuard.ControlEffects
import all ProcessGuard.CustodyEffects

public section

namespace Process.FrameResponseSource

open Process.Effect ProcessGuard ProcessGuard.Posix

def FinalCalls (selected : ∀ {β}, Op β → Bool) : Program Op α → Prop
  | .done _ => True
  | .call operation next =>
      (selected operation = true → ∀ result, ∃ value, next result = .done value) ∧
      ∀ result, FinalCalls selected (next result)

theorem final_invocation_completes (selected : ∀ {β}, Op β → Bool)
    (program : Program Op α) (final : FinalCalls selected program)
    (trace : List (Event Op)) (operation : Op β)
    (invocation : Invokes program trace operation) (chosen : selected operation = true) (result : β) :
    ∃ value, Executes program (trace ++ [⟨β, operation, result⟩]) value := by
  induction invocation with
  | here =>
    obtain ⟨value, done⟩ := final.1 chosen result
    exact ⟨value, .call (done ▸ Executes.done)⟩
  | step remaining ih =>
    obtain ⟨value, completed⟩ := ih (final.2 _) chosen
    exact ⟨value, .call completed⟩

theorem completed_has_no_later_invocation (program : Program Op α)
    (trace : List (Event Op)) (value : α) (completed : Executes program trace value)
    (later : List (Event Op)) (operation : Op β) : ¬ Invokes program (trace ++ later) operation := by
  intro invocation
  induction completed with
  | done => cases invocation
  | call rest ih =>
    cases invocation with
    | step remaining => exact ih remaining

def custodySend : CustodyEffects.Operation daemonPid α → Bool
  | .send _ _ => true
  | _ => false

private theorem custody_respond_final (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response : Response) : FinalCalls custodySend (CustodyEffects.respond descriptor inventory response) :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ => trivial⟩

theorem custody_sends_are_final (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    FinalCalls custodySend (CustodyEffects.program descriptor inventory request) := by
  cases request with
  | ping => trivial
  | register group =>
    refine ⟨(by intro impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> exact custody_respond_final _ _ _
  | confirm token =>
    simp only [CustodyEffects.program]
    split <;> exact custody_respond_final _ _ _
  | abort token =>
    refine ⟨(by intro impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact custody_respond_final _ _ _
  | signal token signal =>
    refine ⟨(by intro impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val with
    | error error => exact custody_respond_final _ _ _
    | ok value => cases value; exact custody_respond_final _ _ _
  | release token =>
    refine ⟨(by intro impossible; cases impossible), ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact custody_respond_final _ _ _

def responseTransaction : ControlEffects.Operation daemonPid α → Bool
  | .send _ _ | .custody _ _ _ => true
  | .clock => false

theorem frame_response_transactions_are_final (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) : FinalCalls responseTransaction (ControlEffects.frame descriptor state bytes) := by
  unfold ControlEffects.frame
  split
  · exact ⟨fun _ result => ⟨_, rfl⟩, fun _ => trivial⟩
  · rename_i request parsed
    cases request <;> try exact ⟨fun _ result => ⟨_, rfl⟩, fun _ => trivial⟩
    refine ⟨(by intro impossible; cases impossible), ?_⟩
    intro observed
    cases observed with
    | error error => trivial
    | ok now =>
      dsimp only [ControlEffects.request]
      split
      · trivial
      · exact ⟨fun _ result => ⟨_, rfl⟩, fun _ => trivial⟩

theorem custody_send_has_no_following_call (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (request : Request) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (operation : CustodyEffects.Operation daemonPid α)
    (invocation : Invokes (CustodyEffects.program descriptor inventory request) trace operation)
    (sending : custodySend operation = true) (result : α)
    (later : List (Event (CustodyEffects.Operation daemonPid))) (next : CustodyEffects.Operation daemonPid β) :
    ¬ Invokes (CustodyEffects.program descriptor inventory request)
      ((trace ++ [⟨α, operation, result⟩]) ++ later) next := by
  obtain ⟨value, completed⟩ := final_invocation_completes custodySend _
    (custody_sends_are_final descriptor inventory request) trace operation invocation sending result
  exact completed_has_no_later_invocation _ _ value completed later next

theorem frame_response_has_no_following_call (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (operation : ControlEffects.Operation daemonPid α)
    (invocation : Invokes (ControlEffects.frame descriptor state bytes) trace operation)
    (responding : responseTransaction operation = true) (result : α)
    (later : List (Event (ControlEffects.Operation daemonPid))) (next : ControlEffects.Operation daemonPid β) :
    ¬ Invokes (ControlEffects.frame descriptor state bytes) ((trace ++ [⟨α, operation, result⟩]) ++ later) next := by
  obtain ⟨value, completed⟩ := final_invocation_completes responseTransaction _
    (frame_response_transactions_are_final descriptor state bytes) trace operation invocation responding result
  exact completed_has_no_later_invocation _ _ value completed later next

def custodyEndpoint (descriptor : Fd) : CustodyEffects.Operation daemonPid α → Prop
  | .send actual _ => actual = descriptor
  | _ => True

private theorem custody_respond_endpoint (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (response : Response) : (CustodyEffects.respond descriptor inventory response).All (custodyEndpoint descriptor) :=
  ⟨rfl, fun _ => trivial⟩

theorem custody_endpoint (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    (CustodyEffects.program descriptor inventory request).All (custodyEndpoint descriptor) := by
  cases request with
  | ping => trivial
  | register group =>
    refine ⟨trivial, ?_⟩
    intro result
    dsimp only
    cases result.val <;> exact custody_respond_endpoint _ _ _
  | confirm token =>
    simp only [CustodyEffects.program]
    split <;> exact custody_respond_endpoint _ _ _
  | abort token =>
    refine ⟨trivial, ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact custody_respond_endpoint _ _ _
  | signal token kind =>
    refine ⟨trivial, ?_⟩
    intro result
    dsimp only
    cases result.val with
    | error error => exact custody_respond_endpoint _ _ _
    | ok value => cases value; exact custody_respond_endpoint _ _ _
  | release token =>
    refine ⟨trivial, ?_⟩
    intro result
    dsimp only
    cases result.val <;> try trivial
    all_goals exact custody_respond_endpoint _ _ _

def controlEndpoint (descriptor : Fd) : ControlEffects.Operation daemonPid α → Prop
  | .send actual _ | .custody actual _ _ => actual = descriptor
  | .clock => True

theorem frame_endpoint (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    (ControlEffects.frame descriptor state bytes).All (controlEndpoint descriptor) := by
  unfold ControlEffects.frame
  split
  · exact ⟨rfl, fun _ => trivial⟩
  · rename_i request parsed
    cases request <;> try exact ⟨rfl, fun _ => trivial⟩
    refine ⟨trivial, ?_⟩
    intro observed
    cases observed with
    | error error => trivial
    | ok now =>
      dsimp only [ControlEffects.request]
      split
      · trivial
      · exact ⟨rfl, fun _ => trivial⟩

theorem invocation_selected (predicate : ∀ {β}, Op β → Prop) (program : Program Op α)
    (all : program.All predicate) (trace : List (Event Op)) (operation : Op β)
    (invocation : Invokes program trace operation) : predicate operation := by
  induction invocation with
  | here => exact all.1
  | step remaining ih => exact ih (all.2 _)

theorem custody_send_uses_descriptor (descriptor actual : Fd) (inventory : RegistrationInventory daemonPid)
    (request : Request) (response : Response) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (invocation : Invokes (CustodyEffects.program descriptor inventory request) trace (.send actual response)) :
    actual = descriptor :=
  invocation_selected (custodyEndpoint descriptor) _ (custody_endpoint descriptor inventory request) trace _ invocation

theorem frame_send_uses_descriptor (descriptor actual : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (invocation : Invokes (ControlEffects.frame descriptor state bytes) trace (.send actual response)) :
    actual = descriptor :=
  invocation_selected (controlEndpoint descriptor) _ (frame_endpoint descriptor state bytes) trace _ invocation

theorem frame_custody_uses_descriptor (descriptor actual : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (inventory : RegistrationInventory daemonPid) (request : Request)
    (trace : List (Event (ControlEffects.Operation daemonPid)))
    (invocation : Invokes (ControlEffects.frame descriptor state bytes) trace (.custody actual inventory request)) :
    actual = descriptor :=
  invocation_selected (controlEndpoint descriptor) _ (frame_endpoint descriptor state bytes) trace _ invocation

private theorem invokes_where (predicate : ∀ {β}, Op β → Prop) (program : Program Op α)
    (trace : List (Event Op)) (operation : Op β) (invocation : Invokes program trace operation)
    (selected : predicate operation) : InvokesWhere predicate program trace := by
  induction invocation with
  | here => exact .here selected
  | step remaining ih => exact .step (ih selected)

theorem frame_custody_origin (descriptor actual : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (inventory : RegistrationInventory daemonPid) (request : Request)
    (trace : List (Event (ControlEffects.Operation daemonPid)))
    (invocation : Invokes (ControlEffects.frame descriptor state bytes) trace (.custody actual inventory request)) :
    actual = descriptor ∧ inventory = state.registrations ∧ trace = [] ∧
      parseRequestBytes bytes = .ok request ∧ request ≠ .ping := by
  have selected := invokes_where (ControlEffects.Operation.Dispatches actual inventory request) _ _ _ invocation
    ⟨rfl, rfl, rfl⟩
  unfold ControlEffects.frame at selected
  split at selected
  · cases selected with
    | here impossible => cases impossible
    | step remaining => cases remaining
  · rename_i command parsed
    cases command <;> simp only [ControlEffects.request] at selected
    case ping =>
      cases selected with
      | here impossible => cases impossible
      | step remaining =>
        dsimp only at remaining
        split at remaining
        · cases remaining
        · split at remaining
          · cases remaining
          · cases remaining with
            | here impossible => cases impossible
            | step rest => cases rest
    all_goals
      cases selected with
      | here exact =>
        obtain ⟨endpoint, registrations, command⟩ := exact
        subst request
        exact ⟨endpoint.symm, registrations.symm, rfl, parsed, by intro impossible; cases impossible⟩
      | step remaining => cases remaining

end Process.FrameResponseSource
