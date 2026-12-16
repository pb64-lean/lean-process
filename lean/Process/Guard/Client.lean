module

public import ProcessGuard.Posix
public import ProcessGuard.Protocol
public import ProcessGuard.Replies
public import Process.Cancellation
public import Process.Effect
public import Std.Async.Timer
public import Std.Sync.CancellationToken
public import Std.Sync.Mutex

public section

/-!
# Process-guard control client

The process guard supplies its supervised child with one full-duplex Unix
socket on descriptor zero. This module provides inherited-channel
validation, serialization, bounded response framing, response grammar, request
typing, failure classification, and heartbeat ownership.  The POSIX layer used
below remains a collection of one-operation adapters.

Application-level shutdown response delivery and grace periods belong to the
caller, not to the guard control protocol.
-/

namespace Process.Guard.Client

open ProcessGuard
open ProcessGuard.Posix


/-- Default interval for renewing the steady-state process-guard lease. -/
def defaultHeartbeatIntervalMs : Nat := 2_000


inductive ConfigurationError where
  | missingControlDescriptor
  | unsupportedControlDescriptor (value : String)
  | unsupportedProtocol (value : Option String)
deriving BEq, DecidableEq, Repr

namespace ConfigurationError

def render : ConfigurationError → String
  | .missingControlDescriptor =>
      ProcessGuard.controlFdEnvironmentVariable ++ " is not set"
  | .unsupportedControlDescriptor value =>
      "Lean guard client requires " ++ ProcessGuard.controlFdEnvironmentVariable ++
        "=0; found " ++ value
  | .unsupportedProtocol _ => "unsupported process guard protocol"

instance : ToString ConfigurationError where
  toString := render

end ConfigurationError

inductive Error where
  | configuration (error : ConfigurationError)
  | transport (error : Errno)
  | protocol (error : ResponseError)
  | rejected (request : Request) (error : Errno)
  | closed
  | requestAlreadyOutstanding
deriving BEq, Repr

namespace Error

def render : Error → String
  | .configuration error => toString error
  | .transport error =>
      s!"process guard transport failed with errno {error}: {Posix.strerror error}"
  | .protocol error => toString error
  | .rejected request error =>
      s!"process guard rejected {request} with errno {error}: {Posix.strerror error}"
  | .closed => "process guard client is closed"
  | .requestAlreadyOutstanding => "process guard request is already outstanding"

instance : ToString Error where
  toString := render

end Error


inductive ChannelPhase where
  | ready
  | awaiting
  | terminal
deriving BEq, DecidableEq, Repr

namespace ChannelPhase

def outstanding : ChannelPhase → Nat
  | .awaiting => 1
  | .ready | .terminal => 0

end ChannelPhase

/--
Proof-bearing state for the serialized control channel.  Exactly one issued
request is unsettled precisely in `awaiting`; ready and terminal states have no
unsettled request.  The private constructor makes that accounting invariant
unforgeable outside this module.
-/
structure ProtocolState where
  private mk ::
  phase : ChannelPhase
  issued : Nat
  settled : Nat
  private accounting : issued = settled + phase.outstanding
deriving Repr

namespace ProtocolState

def initial : ProtocolState := .mk .ready 0 0 rfl

def outstanding (state : ProtocolState) : Nat := state.phase.outstanding

/-- At most one guard request can be in flight. -/
theorem outstanding_le_one (state : ProtocolState) : state.outstanding ≤ 1 := by
  change state.phase.outstanding ≤ 1
  cases state.phase <;> decide

/-- Ready channels have settled every request they issued. -/
theorem ready_has_no_unsettled
    (state : ProtocolState) (ready : state.phase = .ready) :
    state.issued = state.settled := by
  simpa [outstanding, ChannelPhase.outstanding, ready] using state.accounting

/-- Terminal channels have settled every request they issued. -/
theorem terminal_has_no_unsettled
    (state : ProtocolState) (terminal : state.phase = .terminal) :
    state.issued = state.settled := by
  simpa [outstanding, ChannelPhase.outstanding, terminal] using state.accounting

def beginRequest (state : ProtocolState) : Except Error ProtocolState :=
  match phaseEq : state.phase with
  | .ready =>
      let next : ProtocolState := .mk .awaiting (state.issued + 1) state.settled (by
        have settled : state.issued = state.settled :=
          state.ready_has_no_unsettled phaseEq
        simp [ChannelPhase.outstanding, settled])
      .ok next
  | .awaiting => .error .requestAlreadyOutstanding
  | .terminal => .error .closed

def settle (state : ProtocolState) : ProtocolState :=
  match phaseEq : state.phase with
  | .awaiting =>
      .mk .ready state.issued (state.settled + 1) (by
        have accounting := state.accounting
        simp [ChannelPhase.outstanding, phaseEq] at accounting ⊢
        exact accounting)
  | .ready | .terminal => state

def fail (state : ProtocolState) : ProtocolState :=
  match phaseEq : state.phase with
  | .awaiting =>
      .mk .terminal state.issued (state.settled + 1) (by
        have accounting := state.accounting
        simp [ChannelPhase.outstanding, phaseEq] at accounting ⊢
        exact accounting)
  | .ready =>
      .mk .terminal state.issued state.settled (by
        have accounting := state.accounting
        simpa [ChannelPhase.outstanding, phaseEq] using accounting)
  | .terminal => state

def close (state : ProtocolState) : ProtocolState := state.fail

theorem begin_issues_exactly_one
    (state next : ProtocolState) (success : state.beginRequest = .ok next) :
    next.phase = .awaiting ∧
      next.issued = state.issued + 1 ∧
      next.settled = state.settled := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase with
  | ready =>
      simp only [beginRequest, Except.ok.injEq] at success
      subst next
      exact ⟨rfl, rfl, rfl⟩
  | awaiting => simp [beginRequest] at success
  | terminal => simp [beginRequest] at success

theorem settle_awaiting_closes_the_gap
    (state : ProtocolState) (awaiting : state.phase = .awaiting) :
    (state.settle).phase = .ready ∧
      (state.settle).issued = (state.settle).settled := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp_all [settle, ChannelPhase.outstanding]

theorem failure_is_terminal
    (state : ProtocolState) (notTerminal : state.phase ≠ .terminal) :
    (state.fail).phase = .terminal := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp_all [fail]

end ProtocolState

/-- Validate the exact inherited descriptor-zero/staged-protocol launch contract. -/
def validateInheritedChannel
    (controlDescriptor protocol : Option String) :
    Except ConfigurationError Fd := do
  let descriptor ← match controlDescriptor with
    | some value => pure value
    | none => .error .missingControlDescriptor
  if descriptor != "0" then
    .error (.unsupportedControlDescriptor descriptor)
  else if protocol != some ProcessGuard.protocolVersion then
    .error (.unsupportedProtocol protocol)
  else
    pure 0

structure Client where
  private mk ::
  descriptor : Fd
  private protocol : Std.Mutex ProtocolState

namespace Client

private def finishAdoption (descriptor : Fd) (protection : SysResult Unit) : IO Client := do
  match protection with
  | .ok () => pure { descriptor, protocol := ← Std.Mutex.new ProtocolState.initial }
  | .error error =>
      -- EBADF means the slot was already empty. Never close a reused number.
      unless error == Errno.badDescriptor do
        discard <| Posix.closeLinuxConsumed descriptor
      throw (.otherError error s!"protect guard control descriptor: {Posix.strerror error}")

/-- Take exclusive ownership of a full-duplex descriptor. Set close-on-exec
before publishing the client. Failure consumes the descriptor and throws the
original protection error. -/
def ofDescriptor (descriptor : Fd) : IO Client := do
  finishAdoption descriptor (← Posix.setCloseOnExec descriptor)

/-- Open the descriptor-zero capability installed by the native process guard. -/
def fromInheritedStandardInput : IO (Except Error Client) := do
  let controlDescriptor ← IO.getEnv ProcessGuard.controlFdEnvironmentVariable
  let protocol ← IO.getEnv ProcessGuard.protocolEnvironmentVariable
  match validateInheritedChannel controlDescriptor protocol with
  | .error error => pure (.error (.configuration error))
  | .ok descriptor =>
      try pure (.ok (← ofDescriptor descriptor))
      catch
        | .otherError error _ => pure (.error (.transport error))
        | exception => throw exception

def snapshot (client : Client) : IO ProtocolState :=
  client.protocol.atomically get

namespace ReplyEffects

open Process.Effect

inductive Operation : Type → Type where
  | read (descriptor : Fd) : Operation (SysResult ByteArray)

def step (descriptor : Fd) (accumulator : ResponseAccumulator) :
    Program Operation (Sum (Except Error Reply) ResponseAccumulator) :=
  .call (.read descriptor) fun result =>
    match result with
    | .error error =>
        if error == Posix.Errno.interrupted then .done (.inr accumulator)
        else .done (.inl (.error (.transport error)))
    | .ok bytes =>
        if bytes.isEmpty then .done (.inl (.error (.protocol .closedByGuard)))
        else if bytes.size != 1 then .done (.inl (.error (.protocol .invalidReadCount)))
        else match accumulator.feedByte bytes[0]! with
          | .pending next => .done (.inr next)
          | .complete reply => .done (.inl (.ok reply))
          | .failed error => .done (.inl (.error (.protocol error)))

def machine (descriptor : Fd) : Machine Operation ResponseAccumulator (Except Error Reply) :=
  ⟨step descriptor⟩

/-- Native one-byte reads, ignoring only EINTR; no other descriptor contributes bytes. -/
inductive Reads (descriptor : Fd) : List (Event Operation) → List UInt8 → Prop where
  | empty : Reads descriptor [] []
  | interrupted (trace bytes) : Reads descriptor trace bytes →
      Reads descriptor (⟨_, .read descriptor, .error Posix.Errno.interrupted⟩ :: trace) bytes
  | byte (chunk : ByteArray) (trace bytes) : chunk.size = 1 → Reads descriptor trace bytes →
      Reads descriptor (⟨_, .read descriptor, .ok chunk⟩ :: trace) (chunk[0]! :: bytes)

theorem Reads.unique {descriptor : Fd} (left : Reads descriptor trace bytes)
    (right : Reads descriptor trace other) :
    bytes = other := by
  induction left generalizing other with
  | empty => cases right; rfl
  | interrupted trace bytes reads ih =>
      cases right with
      | interrupted _ _ right => exact ih right
  | byte chunk trace bytes size reads ih =>
      cases right with
      | byte _ _ _ _ right => exact congrArg (List.cons chunk[0]!) (ih right)

private theorem step_success (descriptor : Fd) (accumulator : ResponseAccumulator)
    (trace : List (Event Operation)) (reply : Reply)
    (execution : Executes (step descriptor accumulator) trace (.inl (.ok reply))) :
    ∃ bytes : ByteArray, bytes.size = 1 ∧
      accumulator.feedByte bytes[0]! = .complete reply ∧
      trace = [⟨_, .read descriptor, .ok bytes⟩] := by
  cases execution with
  | call execution =>
    rename_i tail result
    cases result with
    | error error =>
      dsimp only at execution
      split at execution <;> cases execution
    | ok bytes =>
      dsimp only at execution
      split at execution
      · cases execution
      · split at execution
        · cases execution
        · rename_i nonempty size
          split at execution
          · cases execution
          · rename_i actual fed
            cases execution
            exact ⟨bytes, by simpa using size, fed, rfl⟩
          · cases execution

private theorem step_next (descriptor : Fd) (accumulator next : ResponseAccumulator)
    (trace : List (Event Operation))
    (execution : Executes (step descriptor accumulator) trace (.inr next)) :
    (next = accumulator ∧ trace = [⟨_, .read descriptor, .error Posix.Errno.interrupted⟩]) ∨
    (∃ bytes : ByteArray, bytes.size = 1 ∧
      accumulator.feedByte bytes[0]! = .pending next ∧
      trace = [⟨_, .read descriptor, .ok bytes⟩]) := by
  cases execution with
  | call execution =>
    rename_i tail result
    cases result with
    | error error =>
      dsimp only at execution
      split at execution
      · rename_i interrupted
        cases execution
        have same : error = Posix.Errno.interrupted := by simpa using interrupted
        subst error
        exact Or.inl ⟨rfl, rfl⟩
      · cases execution
    | ok bytes =>
      dsimp only at execution
      split at execution
      · cases execution
      · split at execution
        · cases execution
        · rename_i nonempty size
          split at execution
          · rename_i actual fed
            cases execution
            exact Or.inr ⟨bytes, by simpa using size, fed, rfl⟩
          · cases execution
          · cases execution

/-- Every successful actual read loop decodes precisely its returned native bytes. -/
theorem read_success_provenance (descriptor : Fd) (accumulator : ResponseAccumulator)
    (trace : List (Event Operation)) (reply : Reply)
    (execution : (machine descriptor).Executes accumulator trace (.ok reply)) :
    ∃ bytes, Reads descriptor trace bytes ∧ accumulator.parse bytes = .ok reply := by
  generalize returned : Except.ok reply = result at execution
  induction execution with
  | done execution =>
      rw [← returned] at execution
      obtain ⟨bytes, size, fed, rfl⟩ := step_success _ _ _ _ execution
      exact ⟨[bytes[0]!], .byte bytes [] [] size .empty, by simp [ResponseAccumulator.parse, fed]⟩
  | next execution remaining ih =>
      obtain ⟨suffix, reads, parsed⟩ := ih returned
      rcases step_next _ _ _ _ execution with ⟨same, rfl⟩ | ⟨bytes, size, fed, rfl⟩
      · cases same
        exact ⟨suffix, .interrupted _ _ reads, parsed⟩
      · exact ⟨bytes[0]! :: suffix, .byte bytes _ _ size reads,
          by simpa [ResponseAccumulator.parse, fed] using parsed⟩

/-- FIFO-delivered bytes of a checked response determine the actual client's reply. -/
theorem read_encoded_response (descriptor : Fd) (response : Response)
    (encoding : Response.Encoding response) (trace : List (Event Operation)) (reply : Reply)
    (execution : (machine descriptor).Executes ResponseAccumulator.empty trace (.ok reply))
    (delivered : Reads descriptor trace encoding.val.toList) : reply = response.reply := by
  obtain ⟨bytes, reads, parsed⟩ := read_success_provenance _ _ _ _ execution
  rw [reads.unique delivered] at parsed
  have encoded := encoding.property.2
  change ResponseAccumulator.empty.parse encoding.val.toList = .ok response.reply at encoded
  exact Except.ok.inj (parsed.symm.trans encoded)

/--
FIFO delivery need only supply a prefix of the attempted checked response. A
successful client read proves that the prefix is the complete response, even
when the supervisor's write has not yet returned.
-/
theorem read_encoded_prefix (descriptor : Fd) (response : Response)
    (encoding : Response.Encoding response) (trace : List (Event Operation)) (reply : Reply)
    (execution : (machine descriptor).Executes ResponseAccumulator.empty trace (.ok reply))
    (delivered : Reads descriptor trace bytes)
    (fifoPrefix : bytes ++ remaining = encoding.val.toList) :
    remaining = [] ∧ reply = response.reply := by
  obtain ⟨actual, reads, parsed⟩ := read_success_provenance _ _ _ _ execution
  rw [reads.unique delivered] at parsed
  have encoded := encoding.property.2
  change ResponseAccumulator.empty.parse encoding.val.toList = .ok response.reply at encoded
  rw [← fifoPrefix] at encoded
  exact ResponseAccumulator.parse_success_prefix _ _ _ _ _ parsed encoded

def invoke : {α : Type} → Operation α → IO α
  | _, .read descriptor => Posix.read descriptor 1

def checked (descriptor : Fd) : IO {result : Except Error Reply //
    ∃ trace, (machine descriptor).Executes ResponseAccumulator.empty trace result} :=
  (machine descriptor).interpret invoke ResponseAccumulator.empty

end ReplyEffects

inductive Result where
  | acknowledged
  | registered (token : RegistrationToken)
  | release (alive : Bool)
deriving BEq, DecidableEq, Repr

def checkReply (request : Request) (reply : Reply) : Except Error Result :=
  match reply with
  | .rejected error => .error (.rejected request error)
  | .ok =>
      match request with
      | .ping | .confirm _ | .abort _ | .signal _ _ => pure .acknowledged
      | .register _ | .release _ => .error (.protocol (.unexpected "OK"))
  | .registered token =>
      match request with
      | .register _ => pure (.registered token)
      | _ => .error (.protocol (.unexpected s!"OK REGISTERED {token}"))
  | .release alive =>
      match request with
      | .release _ => pure (.release alive)
      | _ => .error (.protocol (.unexpected (if alive then "OK 1" else "OK 0")))

/-- A RELEASE acknowledgement cannot be confused with generic OK or another reply. -/
theorem checkReply_release_exact (token : RegistrationToken) (reply : Reply) (alive : Bool) :
    checkReply (.release token) reply = .ok (.release alive) ↔ reply = .release alive := by
  cases reply <;> simp [checkReply, pure, Except.pure]

namespace RequestEffects

open Process.Effect

inductive Operation : Type → Type where
  | publish (state : ProtocolState) : Operation Unit
  | write (descriptor : Fd) (bytes : ByteArray) : Operation (SysResult Unit)
  | read (descriptor : Fd) : Operation {result : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result}
  | close (descriptor : Fd) : Operation (SysResult Unit)

def fail (descriptor : Fd) (state : ProtocolState) (error : Error) :
    Program Operation (Except Error Result) :=
  .call (.publish state.fail) fun () =>
    .call (.close descriptor) fun _ => .done (.error error)

private def transaction (descriptor : Fd) (state : ProtocolState) (request : Request) :
    Program Operation (Except Error Result) :=
  match state.beginRequest with
  | .error error => .done (.error error)
  | .ok awaiting => .call (.publish awaiting) fun () =>
      .call (.write descriptor request.encode) fun written =>
        match written with
        | .error error => fail descriptor awaiting (.transport error)
        | .ok () => .call (.read descriptor) fun received =>
            match received.val with
            | .error error => fail descriptor awaiting error
            | .ok reply =>
                match checkReply request reply with
                | .ok result => .call (.publish awaiting.settle) fun () => .done (.ok result)
                | .error (.rejected rejected error) =>
                    .call (.publish awaiting.settle) fun () => .done (.error (.rejected rejected error))
                | .error error => fail descriptor awaiting error

def program (descriptor : Fd) (state : ProtocolState) (request : Request) :
    Program Operation (Except Error Result) :=
  match request.checkedEncoding with
  | none => .done (.error (.protocol (.unexpected "invalid request encoding")))
  | some _ => transaction descriptor state request

theorem success_has_encoding (descriptor : Fd) (state : ProtocolState) (request : Request)
    (trace : List (Event Operation)) (result : Result)
    (execution : Executes (program descriptor state request) trace (.ok result)) :
    Nonempty (Request.Encoding request) := by
  unfold program at execution
  split at execution
  · cases execution
  · rename_i encoding _
    exact ⟨encoding⟩

private theorem fail_not_success (descriptor : Fd) (state : ProtocolState)
    (error : Error) (trace : List (Event Operation)) (result : Result) :
    ¬ Executes (fail descriptor state error) trace (.ok result) := by
  intro execution
  cases execution with
  | call execution => cases execution with
    | call execution => cases execution

/-- Successful requests write their exact encoding, then accept a request-typed reply. -/
theorem success_corresponds (descriptor : Fd) (state : ProtocolState) (request : Request)
    (trace : List (Event Operation)) (result : Result)
    (execution : Executes (program descriptor state request) trace (.ok result)) :
    ∃ awaiting reply,
      state.beginRequest = .ok awaiting ∧ checkReply request reply = .ok result ∧
      (∃ reads, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty reads (.ok reply)) ∧
      ∃ received, received.val = .ok reply ∧
        trace = [⟨_, .publish awaiting, ()⟩,
          ⟨_, .write descriptor request.encode, .ok ()⟩,
          ⟨_, .read descriptor, received⟩, ⟨_, .publish awaiting.settle, ()⟩] := by
  replace execution : Executes (transaction descriptor state request) trace (.ok result) := by
    unfold program at execution
    split at execution
    · cases execution
    · exact execution
  unfold transaction at execution
  split at execution
  · cases execution
  · rename_i awaiting began
    cases execution with
    | call execution =>
      cases execution with
      | call execution =>
        rename_i tail written
        cases written with
        | error error => exact False.elim (fail_not_success _ _ _ _ _ execution)
        | ok value =>
          cases value
          cases execution with
          | call execution =>
            rename_i tail received
            dsimp only at execution
            generalize returned : received.val = response at execution
            cases response with
            | error error => exact False.elim (fail_not_success _ _ _ _ _ execution)
            | ok reply =>
              dsimp only at execution
              split at execution
              · rename_i accepted checked
                cases execution with
                | call execution =>
                  cases execution
                  refine ⟨awaiting, reply, began, checked, ?_, received, returned, rfl⟩
                  simpa only [returned] using received.property
              · cases execution with
                | call execution => cases execution
              · exact False.elim (fail_not_success _ _ _ _ _ execution)

end RequestEffects

private def RequestEffects.invoke : {α : Type} → RequestEffects.Operation α →
    Std.AtomicT ProtocolState IO α
  | _, .publish state => set state
  | _, .write descriptor bytes => Posix.writeAll descriptor bytes
  | _, .read descriptor => ReplyEffects.checked descriptor
  | _, .close descriptor => Posix.close descriptor

/-- The production interpreter's execution of one client operation. -/
def RequestEffects.Executed
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT ProtocolState IO) world)
    {α : Type} (operation : RequestEffects.Operation α) (before : world)
    (returned : α) (after : world) : Prop :=
  semantics.execute (RequestEffects.invoke operation) before returned after

abbrev CheckedRequest (client : Client) (request : Request) :=
  {result : Except Error Result // ∃ state trace,
    Process.Effect.Executes (RequestEffects.program client.descriptor state request) trace result}

private def requestBody (client : Client) (request : Request) :
    Std.AtomicT ProtocolState IO (CheckedRequest client request) := do
  let current ← get
  let checked ← (RequestEffects.program client.descriptor current request).interpret RequestEffects.invoke
  pure ⟨checked.val, by
    obtain ⟨trace, execution⟩ := checked.property
    exact ⟨current, trace, execution⟩⟩

/-- A property of the client's exclusively owned protocol cell. -/
def ProtocolCell (client : Client) (property : Std.Mutex ProtocolState → Prop) : Prop :=
  property client.protocol

/-- Execution of the actual serialized transaction body. -/
def ExecutesRequestBody (client : Client) (request : Request)
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT ProtocolState IO) (world × ProtocolState))
    (before : world × ProtocolState) (returned : CheckedRequest client request)
    (after : world × ProtocolState) : Prop :=
  semantics.execute (requestBody client request) before returned after

/--
Perform one complete serialized request/response transaction.  Any ambiguous
transport or protocol failure terminally closes the capability: retrying after
a partial write or malformed response could apply an operation twice or pair a
later response with the wrong request.  A well-formed `ERROR errno` is instead
a definitive rejection and leaves the channel usable.
-/
def requestChecked (client : Client) (request : Request) :
    IO (CheckedRequest client request) := do
  try
    client.protocol.atomically (requestBody client request)
  catch exception =>
    -- An exception/cancellation at any point after beginRequest is an
    -- ambiguous control effect. Publish terminal state and close the channel;
    -- the guard then aborts every tentative registration without signaling.
    client.protocol.atomically do
      let current ← get
      set current.fail
      discard <| Posix.close client.descriptor
    throw exception

def request (client : Client) (request : Request) : IO (Except Error Result) := do
  pure (← client.requestChecked request).val

/-- Erased evidence for an exact request's generic OK response. -/
abbrev Acknowledged (request : Request) :=
  { _value : Unit // ∃ descriptor state trace,
      Process.Effect.Executes (RequestEffects.program descriptor state request)
        trace (.ok .acknowledged) }

def acknowledgeChecked (client : Client) (request : Request) (unexpected : String) :
    IO (Except Error (Acknowledged request)) := do
  let checked ← client.requestChecked request
  match returned : checked.val with
  | .ok .acknowledged => pure (.ok ⟨(), by
      refine ⟨client.descriptor, ?_⟩
      simpa only [returned] using checked.property⟩)
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected unexpected)))
  | .error error => pure (.error error)

/-- Erased evidence for REGISTER's exact group and returned token. -/
abbrev Registered (group : ProcessGroupId) (token : RegistrationToken) :=
  { _value : Unit // ∃ descriptor state trace,
      Process.Effect.Executes (RequestEffects.program descriptor state (.register group))
        trace (.ok (.registered token)) }

def registerChecked (client : Client) (group : ProcessGroupId) :
    IO (Except Error (Σ token, Registered group token)) := do
  let checked ← client.requestChecked (.register group)
  match returned : checked.val with
  | .ok (.registered token) => pure (.ok ⟨token, (), by
      refine ⟨client.descriptor, ?_⟩
      simpa only [returned] using checked.property⟩)
  | .ok .acknowledged | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "missing registration token")))
  | .error error => pure (.error error)

def ping (client : Client) : IO (Except Error Unit) := do
  match ← client.request .ping with
  | .ok .acknowledged => pure (.ok ())
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "unexpected typed OK")))
  | .error error => pure (.error error)

def register (client : Client) (processGroup : ProcessGroupId) :
    IO (Except Error RegistrationToken) := do
  pure ((← client.registerChecked processGroup).map Sigma.fst)

def confirm (client : Client) (token : RegistrationToken) :
    IO (Except Error Unit) := do
  pure ((← client.acknowledgeChecked (.confirm token) "unexpected CONFIRM response").map fun _ => ())

def abort (client : Client) (token : RegistrationToken) :
    IO (Except Error Unit) := do
  pure ((← client.acknowledgeChecked (.abort token) "unexpected ABORT response").map fun _ => ())

def signal
    (client : Client) (token : RegistrationToken) (signal : ManagedSignal) :
    IO (Except Error Unit) := do
  match ← client.request (.signal token signal) with
  | .ok .acknowledged => pure (.ok ())
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "unexpected SIGNAL response")))
  | .error error => pure (.error error)

inductive ReleaseResult where
  | alive
  | released
deriving BEq, DecidableEq, Repr

/-- Each positive release response retains its exact serialized wire transaction. -/
structure CheckedRelease (token : RegistrationToken) where
  descriptor : Fd
  value : Except Error ReleaseResult
  acknowledged : value = .ok .released → ∃ state trace,
    Process.Effect.Executes (RequestEffects.program descriptor state (.release token))
      trace (.ok (.release false))

def releaseChecked (client : Client) (token : RegistrationToken) :
    IO (CheckedRelease token) := do
  let checked ← client.requestChecked (.release token)
  let rejected (value : Except Error ReleaseResult)
      (notReleased : value ≠ .ok .released) : CheckedRelease token :=
    ⟨client.descriptor, value, fun same => False.elim (notReleased same)⟩
  match returned : checked.val with
  | .ok (.release true) => pure (rejected (.ok .alive) (by intro same; cases same))
  | .ok (.release false) => pure ⟨client.descriptor, .ok .released, fun _ => by
      simpa only [returned] using checked.property⟩
  | .ok .acknowledged | .ok (.registered _) =>
      pure (rejected (.error (.protocol (.unexpected "unexpected RELEASE response")))
        (by intro same; cases same))
  | .error error => pure (rejected (.error error) (by intro same; cases same))

def release (client : Client) (token : RegistrationToken) :
    IO (Except Error ReleaseResult) := do
  pure (← client.releaseChecked token).value

/-- Idempotently close the owned guard descriptor under the request lock. -/
def close (client : Client) : IO (Except Error Unit) :=
  client.protocol.atomically do
    let current ← get
    if current.phase == .terminal then
      pure (.ok ())
    else
      set current.close
      match ← Posix.close client.descriptor with
      | .ok () => pure (.ok ())
      | .error error => pure (.error (.transport error))

end Client

/-- Positive and platform-bounded heartbeat interval. -/
structure HeartbeatInterval where
  private mk ::
  milliseconds : Nat
  private positive : milliseconds > 0
  private bounded : milliseconds ≤ ProcessGuard.maxTimeoutMs
deriving Repr

namespace HeartbeatInterval

def ofNat? (milliseconds : Nat) : Option HeartbeatInterval :=
  if positive : milliseconds > 0 then
    if bounded : milliseconds ≤ ProcessGuard.maxTimeoutMs then
      some (.mk milliseconds positive bounded)
    else none
  else none

def default : HeartbeatInterval :=
  .mk defaultHeartbeatIntervalMs (by decide) (by decide)

theorem is_positive (interval : HeartbeatInterval) : interval.milliseconds > 0 :=
  interval.positive

theorem is_bounded (interval : HeartbeatInterval) :
    interval.milliseconds ≤ ProcessGuard.maxTimeoutMs := interval.bounded

end HeartbeatInterval

structure HeartbeatOwner where
  private mk ::
  private stopRequested : Std.CancellationToken
  private worker : Task (Except IO.Error Unit)

namespace HeartbeatOwner

/-- Request prompt, idempotent monitor termination. -/
def stop (owner : HeartbeatOwner) : BaseIO Unit :=
  discard <| Process.Cancellation.cancel owner.stopRequested .shutdown

def wait (owner : HeartbeatOwner) : IO Unit := do
  IO.ofExcept (← IO.wait owner.worker)

def hasFinished (owner : HeartbeatOwner) : BaseIO Bool :=
  IO.hasFinished owner.worker

end HeartbeatOwner

private def waitForStopOrInterval
    (stopRequested : Std.CancellationToken) (interval : HeartbeatInterval) : IO Bool :=
  (do
    let timer ← Std.Async.Selector.sleep
      (Std.Time.Millisecond.Offset.ofNat interval.milliseconds)
    let stopped : Std.Async.Selectable Bool :=
      .case stopRequested.selector fun _ => pure true
    let elapsed : Std.Async.Selectable Bool :=
      .case timer fun _ => pure false
    Std.Async.Selectable.one #[stopped, elapsed]).block

private partial def heartbeatLoop
    (client : Client)
    (stopRequested : Std.CancellationToken)
    (onFailure : Error → IO Unit)
    (interval : HeartbeatInterval) : IO Unit := do
  if ← stopRequested.isCancelled then
    pure ()
  else if ← waitForStopOrInterval stopRequested interval then
    pure ()
  else
    match ← client.ping with
    | .ok () => heartbeatLoop client stopRequested onFailure interval
    | .error error =>
        unless ← stopRequested.isCancelled do onFailure error

/--
Renew the guard immediately, then start the owned steady-state monitor.  The
first synchronous PING prevents startup from returning while still relying on
the guard's longer initialization lease.  Subsequent renewals occur every two
seconds by default.  `HeartbeatOwner.stop` wakes the timer race without waiting
for the interval to expire.
-/
def startHeartbeat
    (client : Client)
    (onFailure : Error → IO Unit)
    (interval : HeartbeatInterval := .default) :
    IO (Except Error HeartbeatOwner) := do
  match ← client.ping with
  | .error error =>
      onFailure error
      pure (.error error)
  | .ok () =>
      let stopRequested ← Std.CancellationToken.new
      let worker ← IO.asTask
        (heartbeatLoop client stopRequested onFailure interval)
        Task.Priority.dedicated
      pure (.ok (.mk stopRequested worker))

end Process.Guard.Client
