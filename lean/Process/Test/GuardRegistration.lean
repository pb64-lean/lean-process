import Process.Guard.Registration

namespace Process.Test.GuardRegistration

open ProcessGuard
open ProcessGuard.Posix
open Process.Model.GuardedGroup
open Process.Guard.Registration

private def fail (message : String) : IO α := throw (IO.userError message)
private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do fail message
private def expectEq [BEq α] [Repr α]
    (actual expected : α) (message : String) : IO Unit :=
  unless actual == expected do
    fail s!"{message}: expected {repr expected}, got {repr actual}"

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok left, .ok right => left == right
    | .error left, .error right => left == right
    | _, _ => false

private def processGroup41 : ProcessGroupId :=
  (ProcessGroupId.ofNat? 41).get (by decide)

private def timeout (milliseconds : Nat)
    (valid : (Timeout.ofNat? milliseconds).isSome = true := by native_decide) : Timeout :=
  (Timeout.ofNat? milliseconds).get valid

private def fastSettings : Settings := {
  termTimeout := timeout 4
  killTimeout := timeout 4
  pollInterval := timeout 1
}

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label} failed with errno {error}: {strerror error}"

private def newPair : IO SocketPair := do
  fromSys "socketpair" (← socketPair 0 2_000)
private def closeIgnoringErrors (descriptor : Fd) : IO Unit :=
  discard <| ProcessGuard.Posix.close descriptor

private partial def readLine
    (descriptor : Fd) (pending : ByteArray := ByteArray.empty) : IO (Option String) := do
  match ← read descriptor 1 with
  | .error error =>
      if error == Errno.interrupted then readLine descriptor pending
      else fail s!"test guard read failed: {error}"
  | .ok bytes =>
      if bytes.isEmpty then pure none
      else if bytes[0]! == 10 then
        match String.fromUTF8? pending with
        | some line => pure (some line)
        | none => fail "registrar emitted invalid UTF-8"
      else readLine descriptor (pending.push bytes[0]!)

private def writeResponse (descriptor : Fd) (response : String) : IO Unit := do
  discard <| fromSys "guard response" (← writeAll descriptor response.toUTF8)

private def expectRequest
    (descriptor : Fd) (expected : String) (events : IO.Ref (Array String)) : IO Unit := do
  let some request ← readLine descriptor
    | fail s!"guard channel closed before {expected}"
  events.set ((← events.get).push request)
  expectEq request expected "guard request sequence changed"

private def serveScript
    (descriptor : Fd) (events : IO.Ref (Array String))
    (script : Array (String × String)) : IO Unit :=
  for (request, response) in script do
    expectRequest descriptor request events
    writeResponse descriptor response

private def spawnScript
    (descriptor : Fd) (events : IO.Ref (Array String))
    (script : Array (String × String)) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask (serveScript descriptor events script) Task.Priority.dedicated

private def await (task : Task (Except IO.Error α)) : IO α := do
  IO.ofExcept (← IO.wait task)

private def failuresRef : IO (IO.Ref (Array Error)) := IO.mkRef #[]
private def recordFailure (failures : IO.Ref (Array Error)) (error : Error) : IO Unit := do
  failures.set ((← failures.get).push error)

private def registrarFrom
    (client : Guard.Client.Client) (failures : IO.Ref (Array Error)) : Registrar := {
  client
  settings := fastSettings
  containmentFailure := recordFailure failures
}

private def prepareConfirmed
    (registrar : Registrar) : IO Registration := do
  let tentative ← match ← registrar.prepare processGroup41 with
    | .ok tentative => pure tentative
    | .error error => fail s!"REGISTER failed: {repr error}"
  match ← tentative.confirm with
  | .ok registration => pure registration
  | .error error => fail s!"CONFIRM failed: {repr error}"

def testStagedConfirmAndAtomicRelease : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 7\n"),
    ("CONFIRM 7", "OK\n"),
    ("SIGNAL 7 TERM", "OK\n"),
    ("RELEASE 7", "OK 0\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  expectEq (← registration.terminate) (.ok ()) "confirmed termination failed"
  let closed ← registration.snapshot
  expectEq closed.phase .closed "atomic RELEASE did not close custody"
  expect closed.wasReleased "closed custody lost RELEASE disposition"
  expect (!closed.guardOwned && !closed.signalingAllowed)
    "released custody retained signaling authority"
  expectEq (← registration.close) (.ok ()) "local close was not idempotent"
  expectEq (← events.get) #[
    "REGISTER 41", "CONFIRM 7", "SIGNAL 7 TERM", "RELEASE 7"
  ] "atomic cleanup emitted a non-staged release sequence"
  expectEq (← failures.get).size 0 "healthy release invoked containment"
  discard <| client.close
  await server
  closeIgnoringErrors pair.guard

def testAbortNeverSignals : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 8\n"),
    ("ABORT 8", "OK\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registrar := registrarFrom client failures
  let tentative ← match ← registrar.prepare processGroup41 with
    | .ok tentative => pure tentative
    | .error error => fail s!"tentative REGISTER failed: {repr error}"
  expectEq (← tentative.abort) (.ok ()) "tentative ABORT failed"
  let closed ← tentative.snapshot
  expectEq closed.phase .closed "ABORT did not close tentative custody"
  expect closed.wasAborted "ABORT closure disposition changed"
  expect (!closed.signalingAllowed) "ABORT enabled signaling"
  expectEq (← events.get) #["REGISTER 41", "ABORT 8"]
    "tentative abort emitted a signal"
  expectEq (← failures.get).size 0 "healthy ABORT invoked containment"
  discard <| client.close
  await server
  closeIgnoringErrors pair.guard

private partial def serveEscalation
    (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  expectRequest descriptor "REGISTER 41" events
  writeResponse descriptor "OK REGISTERED 9\n"
  expectRequest descriptor "CONFIRM 9" events
  writeResponse descriptor "OK\n"
  expectRequest descriptor "SIGNAL 9 TERM" events
  writeResponse descriptor "OK\n"
  let rec untilKill : IO Unit := do
    let some request ← readLine descriptor | fail "channel closed before KILL"
    events.set ((← events.get).push request)
    if request == "RELEASE 9" then
      writeResponse descriptor "OK 1\n"
      untilKill
    else if request == "SIGNAL 9 KILL" then
      writeResponse descriptor "OK\n"
    else fail s!"unexpected escalation request: {request}"
  untilKill
  expectRequest descriptor "RELEASE 9" events
  writeResponse descriptor "OK 0\n"

def testLiveReleaseEscalatesToKill : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveEscalation pair.guard events) Task.Priority.dedicated
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  expectEq (← registration.terminate) (.ok ()) "TERM/KILL escalation failed"
  let observed ← events.get
  expect (observed.contains "SIGNAL 9 KILL") "live group was not escalated"
  expectEq observed.back? (some "RELEASE 9")
    "atomic RELEASE was not the final guard operation"
  expectEq (← failures.get).size 0 "successful escalation invoked containment"
  discard <| client.close
  await server
  closeIgnoringErrors pair.guard

def testPollDeadline : IO Unit := do
  let token := (RegistrationToken.ofNat? 1).get (by decide)
  let now ← IO.mkRef 0
  let sleeps ← IO.mkRef #[]
  let invoke : {α : Type} → ReleaseEffects.Operation α → IO α
    | _, .beforeProbe => pure ()
    | _, .mayRelease => pure false
    | _, .clock => now.get
    | _, .sleep ms => do
        sleeps.modify (·.push ms)
        now.modify (· + ms.toNat * 1_000_000)
    | _, .signal .. | _, .release .. => fail "unexpected guard exchange"
  let result ← (ReleaseEffects.step token 600_000 1_000_000 ()).interpret invoke
  expectEq (← sleeps.get) #[1] "poll exceeded the remaining millisecond"
  match result.val with
  | .inl (.ok false) => pure ()
  | _ => fail "expired deadline scheduled another probe"

def testConfirmationAmbiguityRetainsTentativeCustody : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 10\n"),
    ("CONFIRM 10", "MALFORMED\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registrar := registrarFrom client failures
  let tentative ← match ← registrar.prepare processGroup41 with
    | .ok tentative => pure tentative
    | .error error => fail s!"REGISTER failed: {repr error}"
  match ← tentative.confirm with
  | .error (.guard .confirm (.protocol _)) => pure ()
  | .error error => fail s!"confirmation ambiguity changed: {repr error}"
  | .ok _ => fail "confirmation ambiguity returned a registration"
  let custody ← tentative.snapshot
  expectEq custody.phase .tentative "ambiguous CONFIRM forged confirmation"
  expect (!custody.signalingAllowed) "ambiguous CONFIRM enabled local signaling"
  expectEq (← failures.get).size 1 "ambiguous CONFIRM missed containment"
  discard <| client.close
  await server
  closeIgnoringErrors pair.guard

def testReleaseDoesNotReenterObserverAfterGuardRemoval : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 11\n"),
    ("CONFIRM 11", "OK\n"),
    ("SIGNAL 11 TERM", "OK\n"),
    ("RELEASE 11", "OK 0\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  let observations ← IO.mkRef 0
  let observe : IO Unit := do
    let count ← observations.get
    observations.set (count + 1)
    if count > 0 then fail "observer reentered after atomic RELEASE"
  expectEq (← registration.terminateObservingRoot observe) (.ok ())
    "post-RELEASE observer reentry escaped"
  expectEq (← observations.get) 1
    "observer did not run exactly before the RELEASE probe"
  expectEq (← failures.get).size 0
    "healthy observed release invoked containment"
  discard <| client.close
  await server
  closeIgnoringErrors pair.guard

def testThrowingObserverTerminalizesAndRetainsCustody : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 12\n"),
    ("CONFIRM 12", "OK\n"),
    ("SIGNAL 12 TERM", "OK\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  match ← registration.terminateObservingRoot
      (fail "injected observer failure") with
  | .error (.actionException processGroup) =>
      expectEq processGroup processGroup41
        "throwing observer lost process-group identity"
  | .error error => fail s!"throwing observer changed error: {repr error}"
  | .ok () => fail "throwing observer forged cleanup success"
  let custody ← registration.snapshot
  expectEq custody.phase .registered
    "throwing observer erased unresolved guard custody"
  expect custody.guardOwned
    "throwing observer dropped guard ownership without RELEASE"
  let channel ← client.snapshot
  expectEq channel.phase .terminal
    "throwing observer left the ambiguous guard channel reusable"
  expectEq (← failures.get).size 1
    "throwing observer did not invoke containment exactly once"
  await server
  closeIgnoringErrors pair.guard

def testConfirmedActionSerializesRelease : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 18\n"),
    ("CONFIRM 18", "OK\n"),
    ("RELEASE 18", "OK 0\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  let entered ← IO.Promise.new
  let leave ← IO.Promise.new
  let releaseEntered ← IO.Promise.new
  let borrowed ← IO.asTask (registration.withConfirmedCustody do
    entered.resolve ()
    let some () ← IO.wait leave.result? | fail "confirmed-action barrier was dropped"
    pure 37) Task.Priority.dedicated
  let some () ← IO.wait entered.result? | fail "confirmed action did not enter"
  let retiring ← IO.asTask (do
    releaseEntered.resolve ()
    registration.proveAbsent) Task.Priority.dedicated
  let some () ← IO.wait releaseEntered.result? | fail "release did not start"
  try
    IO.sleep 25
    expect (!(← IO.hasFinished retiring)) "RELEASE passed an active confirmed-custody action"
    expectEq (← events.get).size 2 "active gate action allowed a release request"
    leave.resolve ()
    expectEq (← await borrowed) (.ok 37) "confirmed action changed its result"
    expectEq (← await retiring) (.ok ()) "custody did not release after the action"
    let invoked ← IO.mkRef false
    match ← registration.withConfirmedCustody (invoked.set true) with
    | .error (.alreadyReleased group) => expectEq group processGroup41 "closed action changed identity"
    | .error error => fail s!"closed action changed error: {repr error}"
    | .ok () => fail "closed custody ran an action"
    expect (!(← invoked.get)) "closed custody invoked the gate action"
    await server
  finally
    leave.resolve ()
    discard <| IO.wait borrowed
    discard <| IO.wait retiring
    discard <| client.close
    closeIgnoringErrors pair.guard

def testConfirmedActionExceptionUnlocks : IO Unit := do
  let pair ← newPair
  let events ← IO.mkRef #[]
  let server ← spawnScript pair.guard events #[
    ("REGISTER 41", "OK REGISTERED 19\n"),
    ("CONFIRM 19", "OK\n"),
    ("RELEASE 19", "OK 0\n")
  ]
  let client ← Guard.Client.Client.ofDescriptor pair.child
  let failures ← failuresRef
  let registration ← prepareConfirmed (registrarFrom client failures)
  let threw ← try
    discard <| registration.withConfirmedCustody (fail (α := Unit) "injected gate write failure")
    pure false
  catch _ => pure true
  expect threw "confirmed action swallowed its IO exception"
  expectEq (← registration.withConfirmedCustody (pure 41)) (.ok 41)
    "failed gate write did not release the custody lock"
  expectEq (← registration.proveAbsent) (.ok ()) "failed action erased retirement authority"
  await server
  discard <| client.close
  closeIgnoringErrors pair.guard

end Process.Test.GuardRegistration

def main : IO Unit := do
  Process.Test.GuardRegistration.testStagedConfirmAndAtomicRelease
  Process.Test.GuardRegistration.testAbortNeverSignals
  Process.Test.GuardRegistration.testLiveReleaseEscalatesToKill
  Process.Test.GuardRegistration.testPollDeadline
  Process.Test.GuardRegistration.testConfirmationAmbiguityRetainsTentativeCustody
  Process.Test.GuardRegistration.testReleaseDoesNotReenterObserverAfterGuardRemoval
  Process.Test.GuardRegistration.testThrowingObserverTerminalizesAndRetainsCustody
  Process.Test.GuardRegistration.testConfirmedActionSerializesRelease
  Process.Test.GuardRegistration.testConfirmedActionExceptionUnlocks
  IO.println "Process staged guarded terminal registrar tests passed"
