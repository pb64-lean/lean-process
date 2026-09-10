module

public import ProcessGuard.Posix
public import ProcessGuard.Protocol
public import Process.Cancellation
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

/-- Maximum response payload, excluding the terminating newline. -/
def maxResponseBytes : Nat := 128

/-- Default interval for renewing the steady-state process-guard lease. -/
def defaultHeartbeatIntervalMs : Nat := 2_000

inductive ResponseError where
  | embeddedNul
  | invalidUtf8
  | oversized
  | unexpected (line : String)
  | closedByGuard
  | invalidReadCount
deriving BEq, DecidableEq, Repr

namespace ResponseError

def render : ResponseError → String
  | .embeddedNul => "process guard response contains an embedded NUL"
  | .invalidUtf8 => "process guard response is not valid UTF-8"
  | .oversized => "process guard returned an oversized response"
  | .unexpected line =>
      "unexpected process guard response: " ++ if line.isEmpty then "<empty>" else line
  | .closedByGuard => "process guard closed its control socket"
  | .invalidReadCount => "process guard read returned an invalid byte count"

instance : ToString ResponseError where
  toString := render

end ResponseError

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

/-- A response frame whose size bound is true by construction. -/
structure ResponseAccumulator where
  private mk ::
  bytes : ByteArray
  private bounded : bytes.size ≤ maxResponseBytes

instance : BEq ResponseAccumulator where
  beq left right := left.bytes == right.bytes

namespace ResponseAccumulator

def empty : ResponseAccumulator := .mk ByteArray.empty (by decide)

instance : EmptyCollection ResponseAccumulator := ⟨empty⟩

def size (accumulator : ResponseAccumulator) : Nat := accumulator.bytes.size

/-- Every constructible response accumulator remains inside the wire bound. -/
theorem size_le_max (accumulator : ResponseAccumulator) :
    accumulator.size ≤ maxResponseBytes := accumulator.bounded

def push (accumulator : ResponseAccumulator) (byte : UInt8) :
    Except ResponseError ResponseAccumulator :=
  if room : accumulator.bytes.size < maxResponseBytes then
    .ok (.mk (accumulator.bytes.push byte) (by
      simpa [ByteArray.size_push] using Nat.succ_le_of_lt room))
  else
    .error .oversized

theorem successful_push_increases_size
    (accumulator next : ResponseAccumulator) (byte : UInt8)
    (success : accumulator.push byte = .ok next) :
    next.size = accumulator.size + 1 := by
  unfold push at success
  split at success
  · simp only [Except.ok.injEq] at success
    cases success
    simp [size, ByteArray.size_push]
  · contradiction

end ResponseAccumulator

inductive Reply where
  | ok
  | registered (token : RegistrationToken)
  | release (alive : Bool)
  | rejected (error : Errno)
deriving BEq, DecidableEq, Repr

private def afterAsciiPrefix (line leading : String) : String :=
  String.ofList (line.toList.drop leading.length)

private def isAsciiDigit (character : Char) : Bool :=
  let value := character.toNat
  48 ≤ value && value ≤ 57

private def isNonzeroAsciiDigit (character : Char) : Bool :=
  let value := character.toNat
  49 ≤ value && value ≤ 57

/-- Parse `ERROR` followed by a positive decimal errno within signed-int range. -/
private def parseErrorNumber (text : String) : Option Errno := do
  let first :: rest := text.toList | none
  guard (isNonzeroAsciiDigit first && rest.all isAsciiDigit)
  let value ← text.toNat?
  guard (value ≤ ProcessGuard.intMax)
  pure (UInt32.ofNat value)

/-- Parse a complete response after framing removed LF and one optional final CR. -/
def parseResponseLine (bytes : ByteArray) : Except ResponseError Reply := do
  if bytes.findIdx? (· = 0) |>.isSome then
    .error .embeddedNul
  else
    let line ← match String.fromUTF8? bytes with
      | some line => pure line
      | none => .error .invalidUtf8
    if line = "OK" then
      pure .ok
    else if line.startsWith "OK REGISTERED " then
      match ProcessGuard.parseRegistrationToken
          (afterAsciiPrefix line "OK REGISTERED ") with
      | .ok token => pure (.registered token)
      | .error _ => .error (.unexpected line)
    else if line = "OK 0" then
      pure (.release false)
    else if line = "OK 1" then
      pure (.release true)
    else if line.startsWith "ERROR " then
      match parseErrorNumber (afterAsciiPrefix line "ERROR ") with
      | some error => pure (.rejected error)
      | none => .error (.unexpected line)
    else
      .error (.unexpected line)

inductive FeedResult where
  | pending (accumulator : ResponseAccumulator)
  | complete (reply : Reply)
  | failed (error : ResponseError)
deriving BEq

namespace ResponseAccumulator

private def withoutOptionalFinalCarriageReturn (bytes : ByteArray) : ByteArray :=
  match bytes.data.back? with
  | some 13 => bytes.extract 0 (bytes.size - 1)
  | _ => bytes

/--
Consume one wire byte. A single CR immediately before LF is accepted as CRLF
framing; interior CR bytes remain part of the response and fail the grammar.
Every byte still consumes bounded capacity, LF terminates the frame, and NUL is
always fatal.
-/
def feedByte (accumulator : ResponseAccumulator) (byte : UInt8) : FeedResult :=
  if byte = 0 then
    .failed .embeddedNul
  else if byte = 10 then
    match parseResponseLine (withoutOptionalFinalCarriageReturn accumulator.bytes) with
    | .ok reply => .complete reply
    | .error error => .failed error
  else
    match accumulator.push byte with
    | .ok next => .pending next
    | .error error => .failed error

end ResponseAccumulator

/-- Pure helper for a complete, exactly-one-response byte stream. -/
def parseResponseBytes (bytes : ByteArray) : Except ResponseError Reply :=
  let rec loop (remaining : List UInt8) (accumulator : ResponseAccumulator) :=
    match remaining with
    | [] => .error .closedByGuard
    | byte :: rest =>
        match accumulator.feedByte byte with
        | .pending next => loop rest next
        | .failed error => .error error
        | .complete reply =>
            if rest.isEmpty then .ok reply
            else .error (.unexpected "<trailing bytes>")
  loop bytes.toList {}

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

/-- Construct an owning client around a full-duplex descriptor. -/
def ofDescriptor (descriptor : Fd) : IO Client := do
  pure { descriptor, protocol := ← Std.Mutex.new ProtocolState.initial }

/-- Open the descriptor-zero capability installed by the native process guard. -/
def fromInheritedStandardInput : IO (Except Error Client) := do
  let controlDescriptor ← IO.getEnv ProcessGuard.controlFdEnvironmentVariable
  let protocol ← IO.getEnv ProcessGuard.protocolEnvironmentVariable
  match validateInheritedChannel controlDescriptor protocol with
  | .error error => pure (.error (.configuration error))
  | .ok descriptor => pure (.ok (← ofDescriptor descriptor))

def snapshot (client : Client) : IO ProtocolState :=
  client.protocol.atomically get

private partial def readReply
    (descriptor : Fd) (accumulator : ResponseAccumulator := {}) :
    IO (Except Error Reply) := do
  match ← Posix.read descriptor 1 with
  | .error error =>
      if error == Posix.Errno.interrupted then
        readReply descriptor accumulator
      else
        pure (.error (.transport error))
  | .ok bytes =>
      if bytes.isEmpty then
        pure (.error (.protocol .closedByGuard))
      else if bytes.size != 1 then
        pure (.error (.protocol .invalidReadCount))
      else
        match accumulator.feedByte bytes[0]! with
        | .pending next => readReply descriptor next
        | .complete reply => pure (.ok reply)
        | .failed error => pure (.error (.protocol error))

inductive Result where
  | acknowledged
  | registered (token : RegistrationToken)
  | release (alive : Bool)
deriving BEq, DecidableEq, Repr

private def checkReply (request : Request) (reply : Reply) : Except Error Result :=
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

private def terminate
    (client : Client) (state : ProtocolState) (error : Error) :
    Std.AtomicT ProtocolState IO (Except Error Result) := do
  set state.fail
  discard <| Posix.close client.descriptor
  pure (.error error)

/--
Perform one complete serialized request/response transaction.  Any ambiguous
transport or protocol failure terminally closes the capability: retrying after
a partial write or malformed response could apply an operation twice or pair a
later response with the wrong request.  A well-formed `ERROR errno` is instead
a definitive rejection and leaves the channel usable.
-/
def request (client : Client) (request : Request) : IO (Except Error Result) := do
  try
    client.protocol.atomically do
      let current ← get
      match current.beginRequest with
      | .error error => pure (.error error)
      | .ok awaiting =>
          set awaiting
          match ← Posix.writeAll client.descriptor request.encode with
          | .error error => client.terminate awaiting (.transport error)
          | .ok () =>
              match ← readReply client.descriptor with
              | .error error => client.terminate awaiting error
              | .ok reply =>
                  match checkReply request reply with
                  | .ok result =>
                      set awaiting.settle
                      pure (.ok result)
                  | .error (.rejected rejected error) =>
                      set awaiting.settle
                      pure (.error (.rejected rejected error))
                  | .error error => client.terminate awaiting error
  catch exception =>
    -- An exception/cancellation at any point after beginRequest is an
    -- ambiguous control effect. Publish terminal state and close the channel;
    -- the guard then aborts every tentative registration without signaling.
    client.protocol.atomically do
      let current ← get
      set current.fail
      discard <| Posix.close client.descriptor
    throw exception

def ping (client : Client) : IO (Except Error Unit) := do
  match ← client.request .ping with
  | .ok .acknowledged => pure (.ok ())
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "unexpected typed OK")))
  | .error error => pure (.error error)

def register (client : Client) (processGroup : ProcessGroupId) :
    IO (Except Error RegistrationToken) := do
  match ← client.request (.register processGroup) with
  | .ok (.registered token) => pure (.ok token)
  | .ok .acknowledged | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "missing registration token")))
  | .error error => pure (.error error)

def confirm (client : Client) (token : RegistrationToken) :
    IO (Except Error Unit) := do
  match ← client.request (.confirm token) with
  | .ok .acknowledged => pure (.ok ())
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "unexpected CONFIRM response")))
  | .error error => pure (.error error)

def abort (client : Client) (token : RegistrationToken) :
    IO (Except Error Unit) := do
  match ← client.request (.abort token) with
  | .ok .acknowledged => pure (.ok ())
  | .ok (.registered _) | .ok (.release _) =>
      pure (.error (.protocol (.unexpected "unexpected ABORT response")))
  | .error error => pure (.error error)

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

def release (client : Client) (token : RegistrationToken) :
    IO (Except Error ReleaseResult) := do
  match ← client.request (.release token) with
  | .ok (.release true) => pure (.ok .alive)
  | .ok (.release false) => pure (.ok .released)
  | .ok .acknowledged | .ok (.registered _) =>
      pure (.error (.protocol (.unexpected "unexpected RELEASE response")))
  | .error error => pure (.error error)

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
