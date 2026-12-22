module

import all Process.Guard.Client
import all ProcessGuard.Model
meta import ProcessGuard.Replies
import Lean.Elab.Tactic.Decide

open ProcessGuard
open ProcessGuard.Posix
open Process.Guard.Client

namespace Process.Test.GuardClient

theorem parses_canonical_responses :
    (match parseResponseBytes "OK\n".toUTF8 with
     | .ok .ok => true | _ => false) = true ∧
    (match parseResponseBytes "OK REGISTERED 7\n".toUTF8 with
     | .ok (.registered token) => toString token == "7" | _ => false) = true ∧
    (match parseResponseBytes "OK 0\n".toUTF8 with
     | .ok (.release false) => true | _ => false) = true ∧
    (match parseResponseBytes "OK 1\n".toUTF8 with
     | .ok (.release true) => true | _ => false) = true ∧
    (match parseResponseBytes "ERROR 28\n".toUTF8 with
     | .ok (.rejected 28) => true | _ => false) = true := by
  native_decide

theorem only_one_final_carriage_return_is_framing :
    (match parseResponseBytes "OK\r\n".toUTF8 with
     | .ok .ok => true | _ => false) = true ∧
    (match parseResponseBytes "O\rK\r\n".toUTF8 with
     | .error (.unexpected _) => true | _ => false) = true := by
  native_decide

theorem registered_tokens_require_canonical_ascii_decimal :
    (match parseResponseBytes "OK REGISTERED +7\n".toUTF8 with
     | .error (.unexpected _) => true | _ => false) = true ∧
    (match parseResponseBytes "OK REGISTERED  7\n".toUTF8 with
     | .error (.unexpected _) => true | _ => false) = true ∧
    (match parseResponseBytes "OK REGISTERED 07\n".toUTF8 with
     | .error (.unexpected _) => true | _ => false) = true := by
  native_decide

theorem nul_and_invalid_utf8_fail_closed :
    (match parseResponseBytes (ByteArray.mk #[79, 75, 0, 10]) with
     | .error .embeddedNul => true | _ => false) = true ∧
    (match parseResponseBytes (ByteArray.mk #[255, 10]) with
     | .error .invalidUtf8 => true | _ => false) = true := by
  native_decide

def isOversized : Except ResponseError Reply → Bool
  | .error .oversized => true
  | _ => false

def isUnexpected : Except ResponseError Reply → Bool
  | .error (.unexpected _) => true
  | _ => false

theorem response_bound_is_exact :
    (let maximum := ByteArray.mk (Array.replicate maxResponseBytes 65)
     let oversized := ByteArray.mk (Array.replicate (maxResponseBytes + 1) 65)
     let carriageReturnFlood :=
       ByteArray.mk (Array.replicate (maxResponseBytes + 1) 13)
     isOversized (parseResponseBytes (maximum ++ ByteArray.mk #[10])) = false ∧
     isOversized (parseResponseBytes (oversized ++ ByteArray.mk #[10])) = true ∧
     isOversized (parseResponseBytes (carriageReturnFlood ++ ByteArray.mk #[10])) = true) := by
  native_decide

theorem malformed_errno_is_not_a_definitive_rejection :
    isUnexpected (parseResponseBytes "ERROR 0\n".toUTF8) = true ∧
    isUnexpected (parseResponseBytes "ERROR 028\n".toUTF8) = true ∧
    isUnexpected (parseResponseBytes "ERROR +28\n".toUTF8) = true ∧
    isUnexpected (parseResponseBytes "ERROR 2_8\n".toUTF8) = true ∧
    isUnexpected (parseResponseBytes "ERROR 2147483648\n".toUTF8) = true := by
  native_decide

theorem inherited_channel_is_exactly_fd_zero_protocol_two :
    (match validateInheritedChannel (some "0") (some "2") with
     | .ok 0 => true | _ => false) = true ∧
    (match validateInheritedChannel none (some "2") with
     | .error .missingControlDescriptor => true | _ => false) = true ∧
    (match validateInheritedChannel (some "+0") (some "2") with
     | .error (.unsupportedControlDescriptor "+0") => true | _ => false) = true ∧
    (match validateInheritedChannel (some "0") (some "1") with
     | .error (.unsupportedProtocol (some "1")) => true | _ => false) = true := by
  native_decide

theorem production_heartbeat_interval_is_two_seconds :
    HeartbeatInterval.default.milliseconds = 2_000 := rfl

def fail (message : String) : IO α :=
  throw (IO.userError message)

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do fail message

def expectEq [BEq α] [Repr α] (actual expected : α) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {repr expected}, got {repr actual}"

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok left, .ok right => left == right
    | .error left, .error right => left == right
    | _, _ => false

def fromSys (operation : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{operation} failed with errno {error}: {Posix.strerror error}"

def closeIgnoringErrors (descriptor : Fd) : IO Unit := do
  discard <| Posix.close descriptor

def await (task : Task (Except IO.Error α)) : IO α := do
  IO.ofExcept (← IO.wait task)

partial def readLine
    (descriptor : Fd) (pending : ByteArray := ByteArray.empty) : IO (Option String) := do
  match ← Posix.read descriptor 1 with
  | .error error =>
      if error == Posix.Errno.interrupted then
        readLine descriptor pending
      else
        fail s!"test server read failed with errno {error}: {Posix.strerror error}"
  | .ok bytes =>
      if bytes.isEmpty then
        pure none
      else if bytes.size != 1 then
        fail "test server read returned more than one requested byte"
      else
        let byte := bytes[0]!
        if byte == 10 then
          match String.fromUTF8? pending with
          | some line => pure (some line)
          | none => fail "test server received invalid UTF-8"
        else if pending.size >= ProcessGuard.controlBufferSize then
          fail "test server received an oversized request"
        else
          readLine descriptor (pending.push byte)

def writeResponse (descriptor : Fd) (response : ByteArray) : IO Unit := do
  fromSys "test server write" (← Posix.writeAll descriptor response)

def newSocketPair : IO Posix.SocketPair := do
  fromSys "socketpair" (← Posix.socketPair 0 2_000)

def invalidDescriptor : Fd := UInt32.ofNat (2 ^ 32 - 1)

def serveScript
    (descriptor : Fd) (script : Array (String × ByteArray)) : IO Unit := do
  for (expectedRequest, response) in script do
    let some request ← readLine descriptor
      | fail s!"guard client closed before sending {expectedRequest}"
    expectEq request expectedRequest "guard client changed request framing"
    writeResponse descriptor response

def spawnScript
    (descriptor : Fd) (script : Array (String × ByteArray)) :
    IO (Task (Except IO.Error Unit)) :=
  IO.asTask (serveScript descriptor script) Task.Priority.dedicated

def processGroup41 : ProcessGroupId :=
  (ProcessGroupId.ofNat? 41).get (by decide)

def testFullControlSurface : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let server ← spawnScript pair.guard #[
    ("REGISTER 41", "OK REGISTERED 7\n".toUTF8),
    ("CONFIRM 7", "OK\n".toUTF8),
    ("SIGNAL 7 TERM", "OK\n".toUTF8),
    ("RELEASE 7", "OK 1\n".toUTF8),
    ("RELEASE 7", "OK 0\n".toUTF8),
    ("REGISTER 41", "OK REGISTERED 8\n".toUTF8),
    ("ABORT 8", "OK\n".toUTF8)
  ]
  let token ← match ← client.register processGroup41 with
    | .ok token => pure token
    | .error error => fail s!"REGISTER failed: {error}"
  expectEq (← client.confirm token) (.ok ()) "CONFIRM failed"
  expectEq (← client.signal token .term) (.ok ()) "SIGNAL failed"
  expectEq (← client.release token) (.ok .alive) "live RELEASE failed"
  expectEq (← client.release token) (.ok .released) "atomic RELEASE failed"
  let tentative ← match ← client.register processGroup41 with
    | .ok token => pure token
    | .error error => fail s!"second REGISTER failed: {error}"
  expectEq (← client.abort tentative) (.ok ()) "ABORT failed"
  discard <| await server
  expectEq (← client.close) (.ok ()) "client close failed"
  closeIgnoringErrors pair.guard

def testTypedRejectionKeepsChannelUsable : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let server ← spawnScript pair.guard #[
    ("REGISTER 41", "ERROR 28\n".toUTF8),
    ("PING", "OK\n".toUTF8)
  ]
  expectEq (← client.register processGroup41)
    (.error (.rejected (.register processGroup41) 28))
    "well-formed ERROR was not a typed rejection"
  expectEq (← client.ping) (.ok ())
    "typed rejection incorrectly poisoned the channel"
  let state ← client.snapshot
  expectEq state.phase .ready "reused channel was not ready"
  expectEq state.issued 2 "reused channel request count changed"
  expectEq state.settled 2 "reused channel settlement count changed"
  discard <| await server
  discard <| client.close
  closeIgnoringErrors pair.guard

def testConcurrentTransactionsAreSerialized : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let server ← IO.asTask (do
    for _ in [0:16] do
      let some request ← readLine pair.guard
        | fail "concurrent client closed before all requests arrived"
      if request == "PING" then
        writeResponse pair.guard "OK\n".toUTF8
      else if request == "RELEASE 7" then
        writeResponse pair.guard "OK 1\n".toUTF8
      else
        fail s!"concurrent request was interleaved or malformed: {request}")
    Task.Priority.dedicated
  let mut callers : Array (Task (Except IO.Error Unit)) := #[]
  for index in [0:16] do
    let action : IO Unit := do
      if index % 2 == 0 then
        expectEq (← client.ping) (.ok ()) "concurrent PING failed"
      else
        let token := (RegistrationToken.ofNat? 7).get (by decide)
        expectEq (← client.release token) (.ok .alive)
          "concurrent RELEASE failed"
    callers := callers.push (← IO.asTask action Task.Priority.dedicated)
  for caller in callers do discard <| await caller
  discard <| await server
  let state ← client.snapshot
  expectEq state.phase .ready "concurrent client retained an outstanding request"
  expectEq state.issued 16 "concurrent request count changed"
  expectEq state.settled 16 "concurrent settlement count changed"
  discard <| client.close
  closeIgnoringErrors pair.guard

def testProtocolFailure
    (response : ByteArray) (expected : ResponseError) (label : String) : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let server ← spawnScript pair.guard #[("PING", response)]
  match ← client.ping with
  | .error (.protocol actual) => expectEq actual expected label
  | other => fail s!"{label}: expected protocol failure, got {repr other}"
  let state ← client.snapshot
  expectEq state.phase .terminal s!"{label}: malformed channel remained reusable"
  expectEq (← client.ping) (.error .closed)
    s!"{label}: terminal channel accepted another request"
  discard <| await server
  discard <| client.close
  closeIgnoringErrors pair.guard

def testMalformedResponseEdges : IO Unit := do
  testProtocolFailure (ByteArray.mk #[79, 75, 0, 10]) .embeddedNul
    "embedded NUL response"
  testProtocolFailure (ByteArray.mk #[255, 10]) .invalidUtf8
    "invalid UTF-8 response"
  testProtocolFailure
    (ByteArray.mk (Array.replicate (maxResponseBytes + 1) 65) ++ ByteArray.mk #[10])
    .oversized "oversized response"
  testProtocolFailure "OK 1\n".toUTF8 (.unexpected "OK 1")
    "request/response shape mismatch"

def testGuardEof : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let server ← IO.asTask (do
    let some request ← readLine pair.guard
      | fail "client closed before EOF test request"
    expectEq request "PING" "EOF test request changed"
    fromSys "EOF test guard close" (← Posix.close pair.guard))
    Task.Priority.dedicated
  expectEq (← client.ping) (.error (.protocol .closedByGuard))
    "guard EOF was not classified as a protocol loss"
  discard <| await server
  discard <| client.close

private def expectAdoptionFailure (adopt : IO Client) (expected : Errno) : IO Unit := do
  try
    let client ← adopt
    discard <| client.close
    fail "adoption succeeded without descriptor protection"
  catch
    | .otherError error _ => expectEq error expected "adoption changed protection errno"
    | exception => throw exception

def testAdoptionFailure : IO Unit := do
  expectAdoptionFailure (Client.ofDescriptor invalidDescriptor) Errno.badDescriptor
  -- Exercise the failure path with an open, inheritable descriptor.
  let pair ← newSocketPair
  try
    discard <| fromSys "clear FD_CLOEXEC" (← Native.fcntlSetRaw pair.child Constants.fSetFd 0)
    expectAdoptionFailure (Client.finishAdoption pair.child (.error Errno.permissionDenied))
      Errno.permissionDenied
    expectEq (← Native.fcntlGetRaw pair.child Constants.fGetFd) (.error Errno.badDescriptor)
      "failed adoption left the control descriptor open"
  finally
    closeIgnoringErrors pair.guard

-- Adoption succeeds, but the first protocol write fails with EBADF.
private def readOnlyClient : IO Client := do
  let fd ← fromSys "open read-only descriptor" (← Native.openRaw "/dev/null" Constants.oRdonly 0)
  Client.ofDescriptor fd

def testResourceFailureIsTerminal : IO Unit := do
  let client ← readOnlyClient
  expectEq (← client.ping) (.error (.transport Errno.badDescriptor))
    "failed write did not preserve errno"
  let state ← client.snapshot
  expectEq state.phase .terminal "resource failure left the channel reusable"
  expectEq (← client.ping) (.error .closed)
    "resource-failed channel accepted another request"
  expectEq (← client.close) (.ok ()) "terminal close was not idempotent"

partial def serveHeartbeatsUntilEof
    (descriptor : Fd) (count : IO.Ref Nat) : IO Unit := do
  match ← readLine descriptor with
  | none => pure ()
  | some request =>
      expectEq request "PING" "heartbeat sent a non-PING request"
      count.modify (· + 1)
      writeResponse descriptor "OK\n".toUTF8
      serveHeartbeatsUntilEof descriptor count

partial def waitForCount
    (count : IO.Ref Nat) (minimum attempts : Nat) : IO Unit := do
  if (← count.get) >= minimum then
    pure ()
  else if attempts == 0 then
    fail s!"heartbeat did not reach {minimum} requests"
  else
    IO.sleep 5
    waitForCount count minimum (attempts - 1)

def testHeartbeatHasImmediateRenewalAndStoppableOwner : IO Unit := do
  let pair ← newSocketPair
  let client ← Client.ofDescriptor pair.child
  let count ← IO.mkRef 0
  let failure ← IO.mkRef (none : Option Error)
  let server ← IO.asTask (serveHeartbeatsUntilEof pair.guard count)
    Task.Priority.dedicated
  let interval := (HeartbeatInterval.ofNat? 20).get (by decide)
  let owner ← match ← startHeartbeat client (fun error => failure.set (some error)) interval with
    | .ok owner => pure owner
    | .error error => fail s!"heartbeat failed to start: {error}"
  expect ((← count.get) >= 1) "heartbeat start returned before its immediate PING"
  waitForCount count 2 100
  owner.stop
  owner.wait
  let stoppedAt ← count.get
  IO.sleep 80
  expectEq (← count.get) stoppedAt "stopped heartbeat emitted another PING"
  expectEq (← failure.get) none "healthy heartbeat invoked containment failure"
  discard <| client.close
  discard <| await server
  closeIgnoringErrors pair.guard

def testHeartbeatStartupFailureIsReported : IO Unit := do
  let client ← readOnlyClient
  let observed ← IO.mkRef (none : Option Error)
  match ← startHeartbeat client (fun error => observed.set (some error)) with
  | .error (.transport error) =>
      expectEq error Errno.badDescriptor
        "startup heartbeat changed transport errno"
  | .error error => fail s!"startup heartbeat returned wrong failure: {error}"
  | .ok owner =>
      owner.stop
      fail "startup heartbeat unexpectedly created an owner"
  expectEq (← observed.get) (some (.transport Errno.badDescriptor))
    "startup heartbeat did not report containment failure"
  discard <| client.close

end Process.Test.GuardClient

public def main : IO Unit := do
  Process.Test.GuardClient.testFullControlSurface
  Process.Test.GuardClient.testTypedRejectionKeepsChannelUsable
  Process.Test.GuardClient.testConcurrentTransactionsAreSerialized
  Process.Test.GuardClient.testMalformedResponseEdges
  Process.Test.GuardClient.testGuardEof
  Process.Test.GuardClient.testAdoptionFailure
  Process.Test.GuardClient.testResourceFailureIsTerminal
  Process.Test.GuardClient.testHeartbeatHasImmediateRenewalAndStoppableOwner
  Process.Test.GuardClient.testHeartbeatStartupFailureIsReported
  IO.println "Process-guard client tests passed"
