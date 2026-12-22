module

import all Process.Managed
import ProcessGuard.App
import Std.Internal.UV.System

namespace Process.Test.Managed

open ProcessGuard
open ProcessGuard.Posix
open Process.Managed
open Process.Model.Managed

private def fail (message : String) : IO α :=
  throw (IO.userError message)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do fail message

private def expectEq [BEq α] [Repr α]
    (actual expected : α) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {repr expected}, got {repr actual}"

private def expectBytes (actual expected : ByteArray) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {expected.size} bytes, got {actual.size}"

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label} failed: {strerror error}"

private partial def readLine
    (descriptor : Fd) (pending : ByteArray := ByteArray.empty) :
    IO (Option String) := do
  match ← read descriptor 1 with
  | .error error =>
      if error == Errno.interrupted then readLine descriptor pending
      else fail s!"guard read failed: {strerror error}"
  | .ok bytes =>
      if bytes.isEmpty then pure none
      else if bytes[0]! == 10 then
        match String.fromUTF8? pending with
        | some line => pure (some line)
        | none => fail "launcher emitted invalid UTF-8 on the guard channel"
      else readLine descriptor (pending.push bytes[0]!)

private def send (descriptor : Fd) (line : String) : IO Unit := do
  discard <| fromSys "guard response" (← writeAll descriptor line.toUTF8)

private def signalGroupAllowAbsent
    (group : UInt32) (signal : GroupSignal) : IO Unit := do
  match ← signalGroup group signal with
  | .ok () => pure ()
  | .error error =>
      unless error == Errno.noSuchProcess do
        fail s!"signal process group failed: {strerror error}"

private def request (descriptor : Fd) (events : IO.Ref (Array String)) : IO String := do
  let some line ← readLine descriptor | fail "guard channel closed early"
  events.set ((← events.get).push line)
  pure line

private def parseRegisterPid (line : String) : IO String := do
  let fields := line.splitOn " "
  match fields with
  | ["REGISTER", pid] => pure pid
  | _ => fail s!"expected REGISTER, got {line}"

private def serveNaturalExit
    (descriptor : Fd) (events : IO.Ref (Array String)) (retryRelease : Bool := false) : IO Unit := do
  discard <| parseRegisterPid (← request descriptor events)
  send descriptor "OK REGISTERED 1\n"
  expectEq (← request descriptor events) "CONFIRM 1"
    "natural cleanup did not confirm staged custody"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "SIGNAL 1 KILL"
    "natural cleanup was not KILL-first"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "RELEASE 1"
    "natural cleanup did not atomically prove and release absence"
  if retryRelease then
    -- Let the first KILL budget expire while the guard still owns the group.
    IO.sleep 20
    send descriptor "OK 1\n"
    expectEq (← request descriptor events) "SIGNAL 1 KILL" "registration retry lost custody"
    send descriptor "OK\n"
    expectEq (← request descriptor events) "RELEASE 1" "registration retry omitted RELEASE"
  send descriptor "OK 0\n"

private def servePumpFailureCleanup
    (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  let pidText ← parseRegisterPid (← request descriptor events)
  let some pidNat := pidText.toNat?
    | fail s!"REGISTER PID was not decimal: {pidText}"
  let pid := UInt32.ofNat pidNat
  send descriptor "OK REGISTERED 2\n"
  expectEq (← request descriptor events) "CONFIRM 2"
    "pump failure did not confirm staged custody"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "SIGNAL 2 TERM"
    "pump failure did not enter guarded termination"
  signalGroupAllowAbsent pid .term
  send descriptor "OK\n"
  expectEq (← request descriptor events) "RELEASE 2"
    "pump-failure termination did not atomically release absence"
  let alive ← fromSys "pump-failure process-group liveness" (← groupIsAlive pid)
  expect (!alive) "pump containment requested release before root reaping and group absence"
  send descriptor "OK 0\n"

private def serveRegisterRejection
    (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  discard <| parseRegisterPid (← request descriptor events)
  -- Keep this literal: the end-to-end test is specifically pinning the exact
  -- guard response that constitutes definitive EINVAL rejection.
  send descriptor "ERROR 22\n"

private def serveBlockedNaturalExit
    (descriptor : Fd) (events : IO.Ref (Array String))
    (cleanupEntered allowCleanup : IO.Promise Unit) : IO Unit := do
  discard <| parseRegisterPid (← request descriptor events)
  send descriptor "OK REGISTERED 5\n"
  expectEq (← request descriptor events) "CONFIRM 5"
    "blocked cleanup did not confirm staged custody"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "SIGNAL 5 KILL"
    "blocked natural cleanup was not KILL-first"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "RELEASE 5"
    "blocked natural cleanup omitted atomic absence proof"
  cleanupEntered.resolve ()
  let some () ← IO.wait allowCleanup.result?
    | fail "registration-cleanup release promise was dropped"
  send descriptor "OK 0\n"

private partial def serveObservedTerminationAlive
    (descriptor : Fd) (events : IO.Ref (Array String))
    (pid : UInt32) : IO Unit := do
  let line ← request descriptor events
  if line == "SIGNAL 3 KILL" then
    signalGroupAllowAbsent pid .kill
    send descriptor "OK\n"
    serveObservedTerminationAlive descriptor events pid
  else
    expectEq line "RELEASE 3"
      "forced cleanup did not probe the exact registration"
    let alive ← match ← groupIsAlive pid with
      | .ok alive => pure alive
      | .error error => fail s!"process-group liveness failed: {strerror error}"
    send descriptor (if alive then "OK 1\n" else "OK 0\n")
    if alive then
      serveObservedTerminationAlive descriptor events pid
    else pure ()

/--
Unlike the deterministic guard doubles, this server answers atomic `RELEASE`
from kernel liveness. A terminated direct child remains visible to
`kill(-pgid, 0)` while it is a zombie, so managed termination has to consume
the root wait observation while the registrar is polling.
-/
private def serveObservedTermination
    (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  let pidText ← parseRegisterPid (← request descriptor events)
  let some pidNat := pidText.toNat?
    | fail s!"REGISTER PID was not decimal: {pidText}"
  let pid := UInt32.ofNat pidNat
  send descriptor "OK REGISTERED 3\n"
  expectEq (← request descriptor events) "CONFIRM 3"
    "forced cleanup did not confirm staged custody"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "SIGNAL 3 TERM"
    "forced cleanup did not begin with TERM"
  signalGroupAllowAbsent pid .term
  send descriptor "OK\n"
  serveObservedTerminationAlive descriptor events pid

private partial def answerAliveUntilSignal
    (descriptor : Fd) (events : IO.Ref (Array String))
    (expectedSignal : String) : IO Unit := do
  let line ← request descriptor events
  if line == expectedSignal then
    pure ()
  else
    expectEq line "RELEASE 4"
      "retryable termination did not poll the exact registration"
    send descriptor "OK 1\n"
    answerAliveUntilSignal descriptor events expectedSignal

/--
The first complete TERM/KILL attempt proves only that the exact registered
group remains alive.  The second attempt terminates that same group and
publishes atomic absence, exercising retained rather than ambiguous custody.
-/
private def serveRetryableTermination
    (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  let pidText ← parseRegisterPid (← request descriptor events)
  let some pidNat := pidText.toNat?
    | fail s!"REGISTER PID was not decimal: {pidText}"
  let pid := UInt32.ofNat pidNat
  send descriptor "OK REGISTERED 4\n"
  expectEq (← request descriptor events) "CONFIRM 4"
    "retryable termination did not confirm staged custody"
  send descriptor "OK\n"
  expectEq (← request descriptor events) "SIGNAL 4 TERM"
    "retryable termination did not begin with TERM"
  -- Deliberately acknowledge without signaling: both bounded phases must
  -- retain the same registration after positive `OK 1` liveness evidence.
  send descriptor "OK\n"
  answerAliveUntilSignal descriptor events "SIGNAL 4 KILL"
  send descriptor "OK\n"
  answerAliveUntilSignal descriptor events "SIGNAL 4 TERM"
  signalGroupAllowAbsent pid .term
  send descriptor "OK\n"
  expectEq (← request descriptor events) "RELEASE 4"
    "retried termination omitted atomic absence proof"
  send descriptor "OK 0\n"

/-- The exact pinned group disappears and reappears while its original root lives. -/
private def serveGroupRevival (descriptor : Fd) (events : IO.Ref (Array String)) : IO Unit := do
  let text ← parseRegisterPid (← request descriptor events)
  let some pid := text.toNat? | fail "group-revival REGISTER PID is not decimal"
  let pinned ← fromSys "pin group-revival leader" (← openProcessGroupLeader (UInt32.ofNat pid))
  let consumed ← IO.mkRef false
  try
    send descriptor "OK REGISTERED 6\n"
    expectEq (← request descriptor events) "CONFIRM 6" "group-revival confirmation changed"
    send descriptor "OK\n"
    expectEq (← request descriptor events) "SIGNAL 6 TERM" "first group-revival TERM changed"
    expectEq (← fromSys "observe moved group" (← pidfdGroupIsAlive pinned)) true
      "an absent group with a live leader was releasable"
    match ← signalPidfdGroup pinned .term with
    | .error error => expectEq error Errno.noSuchProcess "moved-group TERM error changed"
    | .ok () => fail "moved group remained signalable"
    send descriptor "OK\n"
    expectEq (← request descriptor events) "SIGNAL 6 KILL"
      "RELEASE was issued before the still-live root was reaped"
    send descriptor "OK\n"
    expectEq (← request descriptor events) "SIGNAL 6 TERM"
      "retry did not retain the original registration"
    expectEq (← fromSys "observe revived group" (← pidfdGroupIsAlive pinned)) true
      "same pidfd did not resolve the revived group"
    discard <| fromSys "terminate revived exact group" (← signalPidfdGroup pinned .term)
    send descriptor "OK\n"
    expectEq (← request descriptor events) "RELEASE 6" "reaped root did not permit RELEASE"
    expectEq (← fromSys "observe reaped group" (← pidfdGroupIsAlive pinned)) false
      "RELEASE preceded stable root retirement"
    consumed.set true
    discard <| fromSys "close released group-revival pidfd" (← close pinned)
    send descriptor "OK 0\n"
  finally unless ← consumed.get do discard <| close pinned

def runGroupRevivalChild (parentGroup : UInt32) : IO UInt32 := do
  discard <| fromSys "move workload out of original group" (← setpgid 0 parentGroup)
  let stdout ← IO.getStdout
  stdout.putStr "moved\n"
  stdout.flush
  let input ← fromSys "wait for group revival command" (← read 0 1)
  if input.isEmpty then return 0
  discard <| fromSys "recreate original group" (← setpgid 0 0)
  stdout.putStr "revived\n"
  stdout.flush
  discard <| fromSys "wait for group termination" (← read 0 1)
  pure 0

private def awaitTask (task : Task (Except IO.Error α)) : IO α := do
  IO.ofExcept (← IO.wait task)

private def awaitPromise (promise : IO.Promise Unit) (detail : String) :
    IO Unit := do
  let some () ← IO.wait promise.result?
    | fail detail

private partial def awaitPhase
    (managed : Handle) (expected : Phase) (remaining : Nat := 2_000) :
    IO State := do
  let state ← managed.snapshot
  if state.phase == expected then pure state
  else if remaining == 0 then
    fail s!"timed out waiting for managed phase {repr expected}; got {repr state.phase}"
  else
    -- This bounded observation loop waits on an exact model state; all race
    -- admission and release points themselves are promise-driven below.
    IO.sleep 1
    awaitPhase managed expected (remaining - 1)

private partial def awaitTrue
    (label : String) (flag : IO.Ref Bool) (remaining : Nat := 2_000) : IO Unit := do
  if ← flag.get then pure ()
  else if remaining == 0 then fail s!"timed out waiting for {label}"
  else
    IO.sleep 1
    awaitTrue label flag (remaining - 1)

private def closeIgnoringErrors (descriptor : Fd) : IO Unit := do
  discard <| close descriptor

private def lastValue? (environment : Array (String × String)) (name : String) : Option String :=
  environment.foldl (fun found pair => if pair.1 == name then some pair.2 else found) none

private def fixtureInheritedNames : Array String := #[
  "PATH", "HOME", "LANG", "LC_ALL", "LC_CTYPE", "LOGNAME", "SHELL",
  "TEMP", "TMP", "TMPDIR", "TZ", "USER"
]

private def fixtureEnvironmentPolicy : EnvironmentPolicy := {
  inheritNames := fixtureInheritedNames
  inheritPrefixes := #["LC_"]
  omitInheritedValueMatches := #[
    ("TEMP", "NIX_BUILD_TOP"), ("TMP", "NIX_BUILD_TOP"), ("TMPDIR", "NIX_BUILD_TOP")]
}

private def buildTestEnvironmentFrom (inherited explicit : Array (String × String)) :=
  buildEnvironmentFrom inherited explicit fixtureEnvironmentPolicy

def testEnvironmentReplacement : IO Unit := do
  let permittedEnvironment := fixtureInheritedNames.map fun name =>
    (name, "preserved:" ++ name)
  let credentialEnvironment := #[
    ("SERVICE_API_TOKEN", "synthetic-api-token"),
    ("SESSION_TOKEN", "synthetic-session-token"),
    ("DATABASE_PASSWORD", "synthetic-database-password")
  ]
  let .ok isolated := buildEnvironmentFrom
      (permittedEnvironment ++ credentialEnvironment) #[("EXPLICIT_TOKEN", "caller-value")]
    | fail "explicit-only environment was rejected"
  expectEq isolated #[("EXPLICIT_TOKEN", "caller-value")]
    "default policy inherited ambient values"
  let .ok replacement :=
      buildTestEnvironmentFrom (permittedEnvironment ++ credentialEnvironment) #[]
    | fail "permitted inherited environment was rejected"
  expectEq replacement permittedEnvironment
    "permitted inherited names were not preserved exactly or credentials leaked"
  for (name, _) in credentialEnvironment do
    expectEq (lastValue? replacement name) none
      s!"inherited credential {name} crossed the child boundary"

  let nixBuildTop := "/nix/store/transient-shell-build"
  let nixShellEnvironment := #[
    ("NIX_BUILD_TOP", nixBuildTop),
    ("TEMP", nixBuildTop),
    ("TMP", "/persistent-tmp"),
    ("TMPDIR", nixBuildTop),
    ("PATH", "/nix/bin")
  ]
  let .ok nixReplacement := buildTestEnvironmentFrom nixShellEnvironment #[]
    | fail "Nix shell environment was rejected"
  expectEq (lastValue? nixReplacement "NIX_BUILD_TOP") none
    "NIX_BUILD_TOP crossed the managed-child boundary"
  expectEq (lastValue? nixReplacement "TEMP") none
    "Nix shell TEMP crossed the managed-child boundary"
  expectEq (lastValue? nixReplacement "TMP") (some "/persistent-tmp")
    "persistent TMP was mistaken for the Nix shell build directory"
  expectEq (lastValue? nixReplacement "TMPDIR") none
    "Nix shell TMPDIR crossed the managed-child boundary"
  let .ok explicitNixReplacement :=
      buildTestEnvironmentFrom nixShellEnvironment #[
        ("TEMP", "/explicit-temp"), ("TMPDIR", "/explicit-tmpdir")]
    | fail "explicit temporary environment was rejected"
  expectEq (lastValue? explicitNixReplacement "TEMP") (some "/explicit-temp")
    "explicit TEMP did not restore a filtered inherited grant"
  expectEq (lastValue? explicitNixReplacement "TMPDIR") (some "/explicit-tmpdir")
    "explicit TMPDIR did not restore a filtered inherited grant"
  let .ok noBuildTopReplacement := buildTestEnvironmentFrom #[
      ("TEMP", nixBuildTop), ("TMPDIR", nixBuildTop)] #[]
    | fail "persistent temporary environment was rejected"
  expectEq (lastValue? noBuildTopReplacement "TEMP") (some nixBuildTop)
    "TEMP was filtered without NIX_BUILD_TOP evidence"
  expectEq (lastValue? noBuildTopReplacement "TMPDIR") (some nixBuildTop)
    "TMPDIR was filtered without NIX_BUILD_TOP evidence"
  let .ok emptyBuildTopReplacement := buildTestEnvironmentFrom #[
      ("NIX_BUILD_TOP", ""), ("TEMP", "")] #[]
    | fail "empty NIX_BUILD_TOP environment was rejected"
  expectEq (lastValue? emptyBuildTopReplacement "TEMP") (some "")
    "empty NIX_BUILD_TOP incorrectly classified TEMP as transient"

  let inherited := #[
    ("INTERNAL_SERVICE_TOKEN", "must-not-leak"),
    ("PATH", "/inherited"),
    ("LC_EXPERIMENTAL", "raw"),
    ("HOME", "/home/inherited")
  ]
  let explicit := #[
    ("PATH", "/explicit"),
    ("SAFE_OPERATION_VALUE", "yes")
  ]
  let .ok environment := buildTestEnvironmentFrom inherited explicit
    | fail "valid environment was rejected"
  expectEq (lastValue? environment "INTERNAL_SERVICE_TOKEN") none
    "unlisted daemon state leaked into replacement environment"
  expectEq (lastValue? environment "PATH") (some "/explicit")
    "explicit environment did not override inherited PATH"
  expectEq (lastValue? environment "LC_EXPERIMENTAL") (some "raw")
    "LC_* environment was not inherited"
  expectEq (lastValue? environment "SAFE_OPERATION_VALUE") (some "yes")
    "explicit non-allowlisted environment was dropped"

  match validateEnvironment #[("BAD=NAME", "x")] with
  | .error (.invalidEnvironmentName _) => pure ()
  | _ => fail "environment name containing '=' was accepted"
  let nulValue := "a" ++ String.singleton (Char.ofNat 0) ++ "b"
  match validateEnvironment #[("SAFE", nulValue)] with
  | .error (.environmentContainsNul "SAFE") => pure ()
  | _ => fail "environment value containing NUL was accepted"

def testCommandAndInvocationEdges : IO Unit := do
  match validateCommand #[] with
  | .error .commandRequired => pure ()
  | _ => fail "empty command was accepted"
  match validateCommand #[String.singleton (Char.ofNat 0x2003)] with
  | .error .blankArgv0 => pure ()
  | _ => fail "Unicode-blank argv[0] was accepted"
  let nulArgument := "a" ++ String.singleton (Char.ofNat 0) ++ "b"
  match validateCommand #["/bin/echo", nulArgument] with
  | .error (.commandContainsNul 1) => pure ()
  | _ => fail "NUL command argument was accepted"
  match validateCommand #["/bin/echo", "", " spaced ", "line\nbreak"] with
  | .ok () => pure ()
  | .error error => fail s!"byte-safe command arguments were rejected: {repr error}"

  expectEq
    (childHostArguments ("/run/private/.child-host-x.ready" : System.FilePath) 37
      #["/opt/tool", "", "a b"])
    #["child-host", "--ready-file", "/run/private/.child-host-x.ready",
      "--startup-timeout-ms", "37", "--", "/opt/tool", "", "a b"]
    "child-host argv changed"

def testReadyParserEdges : IO Unit := do
  match parseReadyPayload "READY 1 41\n".toUTF8 41 with
  | .ok () => pure ()
  | .error error => fail s!"valid ready payload was rejected: {repr error}"
  match parseReadyPayload "READY 1 0041\n".toUTF8 41 with
  | .ok () => pure ()
  | .error error => fail s!"zero-padded ready PID was rejected: {repr error}"
  for digits in ["", "+41", " 41", "4_1", "4294967296"] do
    match parseReadyPayload s!"READY 1 {digits}\n".toUTF8 41 with
    | .error (.malformedReady _) => pure ()
    | _ => fail s!"invalid ready PID parsed as a UInt32: {repr digits}"
  match parseReadyPayload "READY 2 41\n".toUTF8 41 with
  | .error (.malformedReady _) => pure ()
  | _ => fail "wrong ready protocol version was accepted"
  match parseReadyPayload "READY 1 42\n".toUTF8 41 with
  | .error (.readyPidMismatch 41 42) => pure ()
  | _ => fail "wrong ready PID was accepted"
  match parseReadyPayload ("READY 1 ".toUTF8 ++ ByteArray.empty.push 0 ++ "\n".toUTF8) 41 with
  | .error (.malformedReady _) => pure ()
  | _ => fail "NUL-framed ready PID was accepted"
  match parseReadyPayload ("READY 1 ".toUTF8 ++ ByteArray.empty.push 0xff ++ "\n".toUTF8) 41 with
  | .error (.malformedReady _) => pure ()
  | _ => fail "invalid-byte ready PID was accepted"
  let oversized := ByteArray.mk (Array.replicate 129 65)
  match parseReadyPayload oversized 41 with
  | .error (.malformedReady _) => pure ()
  | _ => fail "oversized ready payload was accepted"

private def childStdoutSuffix : ByteArray := ByteArray.mk #[0, 0xff, 65, 10]
private def childStderr : ByteArray := ByteArray.mk #[0xfe, 0, 66]

def runManagedChild (slow : Bool := false) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  stdout.write ((← programName).toUTF8 ++ childStdoutSuffix)
  stdout.flush
  stderr.write childStderr
  stderr.flush
  if slow then IO.sleep 1_000
  pure 23

def runStdinEofChild : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let bytes ← input.read 4096
    if bytes.isEmpty then break
    output.write bytes
  output.flush
  pure 31

def runArgvProbeChild : IO UInt32 := do
  let stdout ← IO.getStdout
  stdout.write (← IO.FS.readBinFile "/proc/self/cmdline")
  stdout.flush
  pure 29

private def nixEnvironmentProbeNames : Array String :=
  #["NIX_BUILD_TOP", "TEMP", "TMP", "TMPDIR"]

def runNixEnvironmentProbeChild : IO UInt32 := do
  let stdout ← IO.getStdout
  for name in nixEnvironmentProbeNames do
    let value := (← IO.getEnv name).getD "<absent>"
    stdout.write s!"{name}={value}\n".toUTF8
  stdout.flush
  pure 43

def runGatedMarkerChild (marker : String) : IO UInt32 := do
  IO.FS.writeFile marker "workload-ran\n"
  pure 37

private def nulFrame (values : Array String) : ByteArray :=
  values.foldl (fun framed value =>
    framed ++ value.toUTF8 ++ ByteArray.empty.push 0) ByteArray.empty

def testDefinitiveRegisterRejectionKeepsWorkloadGated : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "rejection socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef (#[] : Array String)
  let server ← IO.asTask (serveRegisterRejection pair.guard events)
    Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let marker := runtime / "workload-ran.marker"
  let containmentFailures ← IO.mkRef (#[] : Array String)
  let runtimeCloseAttempts ← IO.mkRef 0
  let stdinCloseAttempts ← IO.mkRef 0
  let stdoutEnded : IO.Promise Unit ← IO.Promise.new
  let launcher : Launcher := {
    client
    containmentFailure := fun error =>
      containmentFailures.modify (·.push (reprStr error))
  }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child-marker", marker.toString]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
    stdoutEnd := some (stdoutEnded.resolve ())
    hooks := {
      closeRuntimeDirectory := fun descriptor => do
        runtimeCloseAttempts.modify (· + 1)
        close descriptor
      closeStdinHandle := fun handle => do
        stdinCloseAttempts.modify (· + 1)
        closeWriteHandle handle
    }
  }
  try
    let (owner, rejectedGroup) ←
      match ← launcher.launch spec with
      | .error (.retained error owner) =>
          match error with
          | .registrar (.guard .register
                (.rejected (.register rejectedGroup) rejectedError)) => do
              expectEq rejectedError Errno.invalidArgument
                "exact ERROR 22 changed its typed errno"
              pure (owner, rejectedGroup)
          | _ => fail s!"ERROR 22 changed retained classification: {repr error}"
      | .error error =>
          fail s!"ERROR 22 lost retained local-child ownership: {repr error}"
      | .ok _ => fail "ERROR 22 fabricated a managed handle"
    awaitTask server
    let recorded ← events.get
    expectEq recorded.size 1
      "definitive REGISTER rejection emitted another protocol request"
    let rejectedPid ← parseRegisterPid recorded[0]!
    expectEq (toString rejectedGroup) rejectedPid
      "typed rejection did not retain the exact REGISTER process group"

    match ← owner.close with
    | .ok () => pure ()
    | .error error =>
        fail s!"definitive REGISTER rejection did not converge: {repr error}"
    match ← owner.close with
    | .ok () => pure ()
    | .error error =>
        fail s!"converged rejection cleanup was not idempotent: {repr error}"

    expect (!(← marker.pathExists))
      "REGISTER rejection released the gate and ran the workload"
    expectEq (← containmentFailures.get) #[]
      "definitive REGISTER rejection requested containment escalation"
    expectEq (← runtimeCloseAttempts.get) 1
      "rejection cleanup did not consume the runtime directory exactly once"
    expectEq (← stdinCloseAttempts.get) 1
      "rejection cleanup did not consume the local child stdin exactly once"
    expect (← IO.hasFinished stdoutEnded.result?)
      "rejection cleanup returned before the stdout pump reached EOF"
    let pending ← fromSys "poll rejected guard" (← pollOne pair.guard 0)
    expect (!pending.readable)
      "rejection cleanup emitted ABORT, SIGNAL, or RELEASE"
    let channel ← client.snapshot
    expectEq channel.phase .ready
      "definitive rejection left the guard client request in flight"
    expectEq channel.issued 1 "definitive rejection request count changed"
    expectEq channel.settled 1 "definitive rejection settlement count changed"
    -- LaunchCleanupOwner exposes only proof-bearing `close`, not the private
    -- retained supervisor snapshot.  The assertions above cover every public
    -- cleanup effect without claiming the unavailable normal-Handle `.closed`
    -- transition for this pre-registration failure shape.
  finally
    discard <| client.close
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime

def testAwaitWaitsForRegistrationAndPumpCleanup : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "blocked-cleanup socketpair" (← socketPair 0 5_000)
  let events ← IO.mkRef (#[] : Array String)
  let registrationCleanupEntered : IO.Promise Unit ← IO.Promise.new
  let allowRegistrationCleanup : IO.Promise Unit ← IO.Promise.new
  let pumpCleanupEntered : IO.Promise Unit ← IO.Promise.new
  let allowPumpCleanup : IO.Promise Unit ← IO.Promise.new
  let server ← IO.asTask
    (serveBlockedNaturalExit pair.guard events registrationCleanupEntered
      allowRegistrationCleanup) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 10_000
    stdoutEnd := some do
      pumpCleanupEntered.resolve ()
      let some () ← IO.wait allowPumpCleanup.result?
        | fail "pump-cleanup release promise was dropped"
  }
  let managed ←
    match ← ({ client } : Launcher).launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"blocked-cleanup child did not launch: {repr error}"
  let awaiting ← IO.asTask managed.await Task.Priority.dedicated
  try
    awaitPromise registrationCleanupEntered
      "managed await did not enter registration cleanup"
    awaitPromise pumpCleanupEntered
      "stdout pump did not enter its deterministic EOF hook"
    expect (!(← IO.hasFinished awaiting))
      "managed await published terminal state while registration cleanup was blocked"
    let registrationBlocked ← managed.snapshot
    expectEq registrationBlocked.phase .rootExited
      "blocked registration cleanup advanced without an absence proof"
    expect registrationBlocked.rootExitObserved
      "blocked registration cleanup lost the root-exit observation"
    expect registrationBlocked.guardRegistered
      "blocked registration cleanup lost exact guard custody"
    expect (!registrationBlocked.groupAbsenceProved)
      "blocked registration cleanup fabricated group absence"
    expect (!registrationBlocked.registrationHandleClosed)
      "blocked registration cleanup fabricated handle closure"
    expect (!registrationBlocked.pumpsAreDrained)
      "blocked pump cleanup fabricated pump drain"
    expect (!registrationBlocked.uncertain)
      "deterministic cleanup blocking poisoned the supervisor"

    allowRegistrationCleanup.resolve ()
    awaitTask server
    let pumpBlocked ← awaitPhase managed .registrationClosed
    expect (!(← IO.hasFinished awaiting))
      "managed await published terminal state while a pump remained blocked"
    expect pumpBlocked.groupAbsenceProved
      "settled registration cleanup lost group-absence proof"
    expect pumpBlocked.guardCustodyReleased
      "settled registration cleanup retained guard custody"
    expect pumpBlocked.registrationHandleClosed
      "settled registration cleanup retained its local handle"
    expect (!pumpBlocked.pumpsAreDrained)
      "blocked stdout EOF hook was reported drained"
    expect pumpBlocked.logsOpen
      "blocked pump cleanup closed the supervisor model early"

    allowPumpCleanup.resolve ()
    let result ←
      match ← awaitTask awaiting with
      | .ok result => pure result
      | .error error => fail s!"blocked-cleanup await failed: {repr error}"
    expectEq result.exitCode 23 "blocked-cleanup exit code changed"
    let closed ← managed.snapshot
    expectEq closed.phase .closed
      "managed await returned before terminal cleanup publication"
    expect closed.groupAbsenceProved
      "terminal cleanup lacks process-group absence proof"
    expect closed.guardCustodyReleased
      "terminal cleanup retained guard custody"
    expect closed.registrationHandleClosed
      "terminal cleanup retained the local registration handle"
    expect closed.pumpsAreDrained
      "terminal cleanup retained a pump"
    expect (!closed.logsOpen) "terminal cleanup retained open logs"
    expect (!closed.uncertain) "successful terminal cleanup became uncertain"
    expectEq (← events.get).size 4
      "blocked cleanup changed the exact guard protocol"
  finally
    allowRegistrationCleanup.resolve ()
    allowPumpCleanup.resolve ()
    discard <| IO.wait server
    discard <| IO.wait awaiting
    discard <| client.close
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime

def testRealChildKernelArgv : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let command := #[app.toString, "--managed-child-argv", "", " spaced ",
    "line\nbreak"]
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "argv.bin"
    stderrLog := runtime / "argv.stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
  }
  try
    let managed ← match ← ({ client } : Launcher).launch spec with
      | .ok managed => pure managed
      | .error error => fail s!"real argv probe launch failed: {repr error}"
    let result ← match ← managed.await with
      | .ok result => pure result
      | .error error => fail s!"real argv probe await failed: {repr error}"
    expectEq result.exitCode 29 "argv probe exit code changed"
    expectBytes (← IO.FS.readBinFile spec.stdoutLog) (nulFrame command)
      "child-host changed the kernel-visible NUL-framed argv"
    expectEq (← events.get).size 4 "argv probe guard cleanup request count changed"
    awaitTask server
  finally
    discard <| client.close
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime

def testRealLaunchAndRawPumps : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let childStdout := app.toString.toUTF8 ++ childStdoutSuffix
  let stdoutSink ← IO.mkRef ByteArray.empty
  let stderrSink ← IO.mkRef ByteArray.empty
  let stdoutEnded ← IO.mkRef false
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
    stdoutSink := some fun bytes => do
      stdoutSink.set ((← stdoutSink.get) ++ bytes)
    stderrSink := some fun bytes => do
      stderrSink.set ((← stderrSink.get) ++ bytes)
    stdoutEnd := some (stdoutEnded.set true)
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"real managed launch failed: {repr error}"
  let released ← managed.snapshot
  expectEq released.phase .released "launch returned before gate release"
  expect released.logsSecured "gate released without secure logs"
  expect released.readyPidMatches "gate released without matching ready PID"
  expect released.guardRegistered "gate released without guard registration"

  let result ←
    match ← managed.await with
    | .ok result => pure result
    | .error error => fail s!"real managed await failed: {repr error}"
  expectEq result.exitCode 23 "managed child exit code changed"
  expectEq result.stdoutBytes childStdout.size "stdout byte count changed"
  expectEq result.stderrBytes childStderr.size "stderr byte count changed"
  expectBytes (← IO.FS.readBinFile (runtime / "stdout.bin")) childStdout
    "stdout log decoded or changed invalid bytes"
  expectBytes (← IO.FS.readBinFile (runtime / "stderr.bin")) childStderr
    "stderr log decoded or changed invalid bytes"
  expectBytes (← stdoutSink.get) childStdout
    "stdout sink did not receive the persisted raw bytes"
  expectBytes (← stderrSink.get) childStderr
    "stderr sink did not receive the persisted raw bytes"
  expect (← stdoutEnded.get) "stdout EOF callback was not delivered"
  let closed ← managed.snapshot
  expectEq closed.phase .closed "managed completion was published before cleanup"
  expect closed.groupAbsenceProved "completion lacks process-group absence proof"
  expect closed.guardCustodyReleased "completion retained external guard custody"
  expect closed.registrationHandleClosed
    "completion retained the local guard-registration handle"
  expect closed.pumpsAreDrained "completion retained undrained pumps"
  expectEq (← events.get).size 4 "guard cleanup request count changed"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testTransientNixEnvironmentIsFilteredAtSpawn : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let mut previous : Array (Option String) := #[]
  for name in nixEnvironmentProbeNames do
    previous := previous.push (← IO.getEnv name)
  try
    let nixBuildTop := runtime.toString
    Std.Internal.UV.System.osSetenv "NIX_BUILD_TOP" nixBuildTop
    Std.Internal.UV.System.osSetenv "TEMP" nixBuildTop
    Std.Internal.UV.System.osSetenv "TMP" "/persistent-tmp"
    Std.Internal.UV.System.osSetenv "TMPDIR" nixBuildTop
    let pair ← fromSys "Nix environment socketpair" (← socketPair 0 2_000)
    let events ← IO.mkRef #[]
    let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
    let client ← Process.Guard.Client.Client.ofDescriptor pair.child
    let app ← IO.appPath
    let spec : Spec := {
      environmentPolicy := fixtureEnvironmentPolicy,
      childHost := app
      command := #[app.toString, "--managed-child-nix-environment"]
      cwd := runtime
      runtimeDirectory := runtime
      stdoutLog := runtime / "stdout.bin"
      stderrLog := runtime / "stderr.bin"
      environment := #[("TEMP", "/explicit-temp")]
      startupTimeoutMs := 2_000
      termTimeoutMs := 200
      killTimeoutMs := 200
      drainTimeoutMs := 2_000
    }
    let managed ←
      match ← ({ client } : Launcher).launch spec with
      | .ok managed => pure managed
      | .error error => fail s!"Nix environment child did not launch: {repr error}"
    let result ←
      match ← managed.await with
      | .ok result => pure result
      | .error error => fail s!"Nix environment child did not settle: {repr error}"
    expectEq result.exitCode 43 "Nix environment probe exit code changed"
    let expected :=
      "NIX_BUILD_TOP=<absent>\n" ++
      "TEMP=/explicit-temp\n" ++
      "TMP=/persistent-tmp\n" ++
      "TMPDIR=<absent>\n"
    expectBytes (← IO.FS.readBinFile (runtime / "stdout.bin")) expected.toUTF8
      "actual managed spawn bypassed the transient Nix environment filter"
    discard <| client.close
    awaitTask server
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime
  finally
    for index in [0:nixEnvironmentProbeNames.size] do
      let name := nixEnvironmentProbeNames[index]!
      match previous[index]! with
      | some value => Std.Internal.UV.System.osSetenv name value
      | none => Std.Internal.UV.System.osUnsetenv name

def testTerminationReapsRootDuringGroupProof : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask
    (serveObservedTermination pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child-slow"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"termination child did not launch: {repr error}"
  let result ←
    match ← managed.terminate with
    | .ok result => pure result
    | .error error => fail s!"real-liveness termination failed: {repr error}"
  expect (result.exitCode != 23)
    "forced termination unexpectedly observed natural completion"
  let closed ← managed.snapshot
  expectEq closed.phase .closed
    "forced termination returned before proven cleanup"
  expect closed.groupAbsenceProved
    "forced termination lacks real process-group absence proof"
  expect ((← events.get).size ≥ 4)
    "forced termination omitted the guard proof sequence"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testGroupRevivalRetainsCustodyUntilRootReaped : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "group-revival socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveGroupRevival pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let parentGroup ← getpgrp
  let moved ← IO.Promise.new
  let revived ← IO.Promise.new
  let output ← IO.mkRef ""
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy
    childHost := app
    command := #[app.toString, "--managed-child-group-revival", toString parentGroup]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 40
    killTimeoutMs := 40
    drainTimeoutMs := 2_000
    stdoutSink := some fun bytes => do
      let previous ← output.get
      let next := previous ++ String.fromUTF8! bytes
      output.set next
      if !previous.contains "moved\n" && next.contains "moved\n" then moved.resolve ()
      if !previous.contains "revived\n" && next.contains "revived\n" then revived.resolve ()
  }
  let managed ← match ← ({ client } : Launcher).launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"group-revival workload did not launch: {repr error}"
  try
    awaitPromise moved "group-revival root did not leave its original group"
    match ← managed.terminate with
    | .error (.registrar (.remainedAlive _)) => pure ()
    | .error error => fail s!"unreaped root changed bounded failure: {repr error}"
    | .ok _ => fail "unreaped root was published complete"
    let retained ← managed.snapshot
    expectEq retained.phase .released "unreaped root lost registration custody"
    expect (!retained.uncertain) "bounded root wait poisoned retained custody"
    match ← managed.writeStdin (ByteArray.empty.push 1) with
    | .ok () => pure ()
    | .error error => fail s!"group-revival command failed: {repr error}"
    awaitPromise revived "original root did not recreate the same group"
    let completion ← match ← managed.terminateChecked with
      | .ok completion => pure completion
      | .error error => fail s!"revived group did not settle: {repr error}"
    expect (completion.result.exitCode != 0) "revived root exited without exact-group signal"
    awaitTask server
    expectEq (← events.get).size 6 "group-revival retry changed the guarded sequence"
  finally
    discard <| managed.closeStdin
    discard <| managed.await
    discard <| client.close
    closeIgnoringErrors pair.guard
    discard <| IO.wait server
    IO.FS.removeDirAll runtime

def testRemainedAliveRetainsRetryAuthority : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask
    (serveRetryableTermination pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child-stdin-eof"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 40
    killTimeoutMs := 40
    drainTimeoutMs := 2_000
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error =>
        fail s!"retryable-termination child did not launch: {repr error}"
  match ← managed.terminate with
  | .error (.registrar (.remainedAlive _)) => pure ()
  | .error error =>
      fail s!"bounded live group changed classification: {repr error}"
  | .ok _ => fail "bounded live group fabricated termination success"
  let retained ← managed.snapshot
  expectEq retained.phase .released
    "bounded live group advanced without an absence proof"
  expect (!retained.uncertain)
    "definitive live-group evidence poisoned retained retry authority"

  let result ←
    match ← managed.terminate with
    | .ok result => pure result
    | .error error =>
        fail s!"retained termination retry did not recover: {repr error}"
  expect (result.exitCode != 31)
    "retried termination observed an unexpected natural stdin EOF"
  let closed ← managed.snapshot
  expectEq closed.phase .closed
    "retained termination retry returned before proven cleanup"
  expect closed.groupAbsenceProved
    "retained termination retry omitted group-absence evidence"
  let recorded ← events.get
  expectEq (recorded.filter (fun event => event == "SIGNAL 4 TERM")).size 2
    "retained termination did not retry TERM exactly once"
  expectEq (recorded.filter (fun event => event == "SIGNAL 4 KILL")).size 1
    "retained termination repeated or omitted the first KILL"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testSinkFailureContainsAfterPersisting : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (servePumpFailureCleanup pair.guard events)
    Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let expectedStdout := app.toString.toUTF8 ++ childStdoutSuffix
  let sinkFailed ← IO.mkRef false
  let runtimeCloseAttempts ← IO.mkRef 0
  let stdinCloseAttempts ← IO.mkRef 0
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child-slow"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 500
    killTimeoutMs := 500
    drainTimeoutMs := 2_000
    stdoutSink := some fun _ => do
      sinkFailed.set true
      throw (IO.userError "injected sink failure")
    hooks := {
      closeRuntimeDirectory := fun descriptor => do
        runtimeCloseAttempts.modify (· + 1)
        -- Reproduce Linux's consumed-descriptor error path: the numeric fd is
        -- no longer authority even though the wrapper reports a failure.
        match ← close descriptor with
        | .error error => pure (.error error)
        | .ok () => pure (.error Errno.io)
      closeStdinHandle := fun handle => do
        stdinCloseAttempts.modify (· + 1)
        if (← stdinCloseAttempts.get) == 1 then pure (.error Errno.io)
        else closeWriteHandle handle
    }
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"sink-failure child did not launch: {repr error}"
  awaitTrue "injected pump failure" sinkFailed
  match ← managed.await with
  | .error (error@(.process "close exited child stdin" _)) =>
      expect error.cleanupRetryable "permanent diagnostics hid retained stdin authority"
  | .error error => fail s!"lost pending stdin cleanup: {repr error}"
  | .ok _ => fail "sink failure reported managed success"
  expectBytes (← IO.FS.readBinFile (runtime / "stdout.bin")) expectedStdout
    "sink failure occurred before the raw bytes reached the log"
  let uncertain ← managed.snapshot
  expect uncertain.uncertain "pump resource failure did not freeze supervisor success"
  expectEq (← runtimeCloseAttempts.get) 1
    "pump failure did not consume the runtime directory exactly once"
  expectEq (← stdinCloseAttempts.get) 1
    "pump failure did not retain the failed post-exit stdin owner"
  match ← managed.await with
  | .error (error@(.pump .stdout detail)) =>
      expect (!error.cleanupRetryable) "permanent pump error requested another retry"
      expect (detail.contains "sink failed after log write")
        "terminal pump failure replay changed classification"
  | .error error => fail s!"terminal pump failure replay changed: {repr error}"
  | .ok _ => fail "terminal pump failure replay became success"
  expectEq (← runtimeCloseAttempts.get) 1
    "terminal failure retried a consumed runtime-directory descriptor"
  expectEq (← stdinCloseAttempts.get) 2
    "terminal failure was published before retained stdin cleanup succeeded"
  match ← managed.await with
  | .error (.pump .stdout _) => pure ()
  | .error error => fail s!"stable pump failure replay changed: {repr error}"
  | .ok _ => fail "stable pump failure replay became success"
  expectEq (← stdinCloseAttempts.get) 2
    "stable terminal replay retried discharged stdin ownership"
  expectEq (← events.get).size 4 "pump failure cleanup request count changed"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

private partial def tryUntilExited
    (managed : Handle) (remaining : Nat := 2_000) :
    IO (Except Error (Option Result)) := do
  match ← managed.tryAwait with
  | .ok none =>
      if remaining == 0 then
        fail "timed out waiting for managed child exit"
      else
        IO.sleep 1
        tryUntilExited managed (remaining - 1)
  | result => pure result

private partial def tryUntilDrainCompletes
    (managed : Handle) (remaining : Nat := 2_000) :
    IO (Except Error (Option Result)) := do
  match ← managed.tryAwait with
  | .error (.pumpDrainTimedOut _) =>
      if remaining == 0 then
        fail "timed out waiting for retained pump drain to complete"
      else
        IO.sleep 1
        tryUntilDrainCompletes managed (remaining - 1)
  | result => pure result

/-- Reject RELEASE after reaping, with either a paused pump or a failed stdin close. -/
private def testFailedReleaseRetiresLocalOwners (terminate : Bool) : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (do
    discard <| parseRegisterPid (← request pair.guard events)
    send pair.guard "OK REGISTERED 7\n"
    expectEq (← request pair.guard events) "CONFIRM 7" "missing confirmation"
    send pair.guard "OK\n"
    expectEq (← request pair.guard events) (if terminate then "SIGNAL 7 TERM" else "SIGNAL 7 KILL")
      "wrong signal before failed release"
    send pair.guard "OK\n"
    expectEq (← request pair.guard events) "RELEASE 7" "missing release"
    send pair.guard "ERROR 22\n") Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let allowDrain ← IO.Promise.new
  let stdinAttempts ← IO.mkRef 0
  let dirAttempts ← IO.mkRef 0
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    drainTimeoutMs := 20
    stdoutEnd := some (awaitPromise allowDrain "lost pump release")
    hooks := {
      closeRuntimeDirectory := fun fd => do
        dirAttempts.modify (· + 1)
        close fd
      closeStdinHandle := fun handle => do
        stdinAttempts.modify (· + 1)
        if terminate && (← stdinAttempts.get) == 1 then pure (.error Errno.io)
        else closeWriteHandle handle
    }
  }
  try
    let managed ← match ← ({ client } : Launcher).launch spec with
      | .ok handle => pure handle
      | .error error => fail s!"failed-release fixture did not launch: {repr error}"
    if terminate then
      match ← managed.terminate with
      | .error (error@(.process "close exited child stdin" _)) =>
          expect error.cleanupRetryable "failed RELEASE hid pending stdin"
      | result => fail s!"expected retryable stdin failure, got {repr result}"
      expectEq (← dirAttempts.get) 1 "failed RELEASE stranded the directory"
    match ← managed.await with
    | .error (error@(.pumpDrainTimedOut 20)) =>
        expect error.cleanupRetryable "failed RELEASE hid the pump timeout"
    | result => fail s!"expected pending pump drain, got {repr result}"
    expect (← managed.snapshot).uncertain "permanent RELEASE failure allowed success"
    expectEq (← stdinAttempts.get) (if terminate then 2 else 1) "stdin ownership was lost"
    expectEq (← dirAttempts.get) 1 "directory was not retired exactly once"
    expect (← managed.child.atomically get).isNone "retired stdin still had a child owner"
    discard <| fromSys "paused pump must still own stdout" (← statDescriptor managed.stdoutLog)
    allowDrain.resolve ()
    match ← tryUntilDrainCompletes managed with
    | .error (error@(.registrar (.guard .release (.rejected _ 22)))) =>
        expect (!error.cleanupRetryable) "settled rejection was still retryable"
    | result => fail s!"lost original RELEASE diagnostic: {repr result}"
    for fd in [managed.stdoutLog, managed.stderrLog, managed.runtimeDirectory.descriptor] do
      expect (← statDescriptor fd).toOption.isNone "terminal rejection left an open descriptor"
    expectBytes (← IO.FS.readBinFile spec.stderrLog) childStderr "failed RELEASE lost stderr"
    match ← managed.terminate with
    | .error (.registrar (.guard .release (.rejected _ 22))) => pure ()
    | result => fail s!"failed RELEASE replay changed: {repr result}"
    expectEq (← events.get).size 4 "failed RELEASE replayed guard cleanup"
    expectEq (← dirAttempts.get) 1 "failed RELEASE replayed directory retirement"
    awaitTask server
  finally
    allowDrain.resolve ()
    discard <| client.close
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime

def testTryAwaitResumesAfterDrainTimeout : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let runtimeCloseAttempts ← IO.mkRef 0
  let stdoutEnded ← IO.mkRef false
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 20
    stdoutEnd := some (IO.sleep 200 *> stdoutEnded.set true)
    hooks := {
      closeRuntimeDirectory := fun descriptor => do
        runtimeCloseAttempts.modify (· + 1)
        close descriptor
    }
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"drain-timeout child did not launch: {repr error}"
  match ← tryUntilExited managed with
  | .error (.pumpDrainTimedOut 20) => pure ()
  | .error error => fail s!"drain timeout changed classification: {repr error}"
  | .ok result => fail s!"drain timeout unexpectedly completed: {repr result}"
  let pending ← managed.snapshot
  expectEq pending.phase .registrationClosed
    "retryable drain timeout lost completed guard cleanup"
  expect (!pending.uncertain)
    "retryable drain timeout poisoned otherwise-definitive custody"
  expectEq (← runtimeCloseAttempts.get) 1
    "drain timeout retained the runtime-directory descriptor"

  awaitTrue "delayed stdout EOF callback" stdoutEnded
  let result ←
    match ← tryUntilDrainCompletes managed with
    | .ok (some result) => pure result
    | .ok none => fail "retained exit observation was lost during retry"
    | .error error => fail s!"drain retry did not recover: {repr error}"
  expectEq result.exitCode 23 "drain retry lost the retained exit code"
  expectEq (← runtimeCloseAttempts.get) 1
    "drain retry reclosed the runtime-directory descriptor"
  let closed ← managed.snapshot
  expectEq closed.phase .closed "successful drain retry did not publish completion"
  expectEq (← events.get).size 4 "drain retry repeated guard cleanup"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testRuntimeDirectoryCloseErrorIsOneShot : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events true) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let closeAttempts ← IO.mkRef 0
  let allowDrain ← IO.Promise.new
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 10
    drainTimeoutMs := 20
    stdoutEnd := some (awaitPromise allowDrain "drain permission dropped")
    hooks := {
      closeRuntimeDirectory := fun descriptor => do
        closeAttempts.modify (· + 1)
        match ← close descriptor with
        | .error error => pure (.error error)
        | .ok () => pure (.error Errno.io)
    }
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"runtime-close child did not launch: {repr error}"
  try
    match ← managed.await with
    | .error (error@(.registrar (.remainedAlive _))) =>
        expect error.cleanupRetryable "runtime close hid retained registration"
    | .error error => fail s!"registration retry classification changed: {repr error}"
    | .ok _ => fail "live registration reported success"
    expectEq (← managed.snapshot).phase .rootExited "missing RELEASE advanced custody"
    expectEq (← closeAttempts.get) 1 "registration timeout skipped directory cleanup"
    match ← managed.terminate with
    | .error (error@(.pumpDrainTimedOut 20)) =>
        expect error.cleanupRetryable "runtime close hid retained pump cleanup"
    | .error error => fail s!"drain retry classification changed: {repr error}"
    | .ok _ => fail "pending pump reported success"
    expectEq (← managed.snapshot).phase .registrationClosed "registration retry failed"
  finally
    allowDrain.resolve ()
  match ← tryUntilDrainCompletes managed with
  | .error (.fileSystem "close runtime directory" error) =>
      expectEq error Errno.io "runtime close error changed errno"
  | .error error => fail s!"runtime close error changed: {repr error}"
  | .ok _ => fail "injected runtime close error returned success"
  match ← managed.await with
  | .error (.fileSystem "close runtime directory" error) =>
      expectEq error Errno.io "cached runtime close error changed errno"
  | .error error => fail s!"cached runtime close error changed: {repr error}"
  | .ok _ => fail "cached runtime close error became success"
  expectEq (← closeAttempts.get) 1
    "runtime close error retried a consumed descriptor"
  let uncertain ← managed.snapshot
  expectEq uncertain.phase .registrationClosed
    "runtime close uncertainty published false completion"
  expect uncertain.uncertain
    "runtime close uncertainty did not freeze supervisor success"
  expectEq (← events.get).size 6 "runtime close error repeated guard cleanup"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testPostExitStdinCloseFailureIsRetryable : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let closeAttempts ← IO.mkRef 0
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
    hooks := {
      closeStdinHandle := fun handle => do
        closeAttempts.modify (· + 1)
        if (← closeAttempts.get) == 1 then pure (.error Errno.io)
        else closeWriteHandle handle
    }
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"post-exit stdin child did not launch: {repr error}"
  match ← managed.await with
  | .error (.process "close exited child stdin" detail) =>
      expect (!detail.isEmpty) "post-exit stdin close lost errno detail"
  | .error error => fail s!"post-exit stdin close failure changed: {repr error}"
  | .ok _ => fail "post-exit stdin close failure reported success"
  let retryable ← managed.snapshot
  expectEq retryable.phase .registrationClosed
    "post-exit stdin failure repeated or lost guard cleanup"
  expect (!retryable.uncertain)
    "retryable stdin Handle ownership was made terminal"
  expectEq (← closeAttempts.get) 1
    "post-exit stdin failure did not retain one retry owner"

  let result ←
    match ← managed.await with
    | .ok result => pure result
    | .error error => fail s!"post-exit stdin retry did not recover: {repr error}"
  expectEq result.exitCode 23 "post-exit stdin retry lost exit status"
  expectEq (← closeAttempts.get) 2
    "post-exit stdin retry did not consume the retained Handle once"
  let closed ← managed.snapshot
  expectEq closed.phase .closed
    "post-exit stdin retry did not publish final completion"
  expectEq (← events.get).size 4
    "post-exit stdin retry repeated guard cleanup"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testCloseStdinFailureRetainsRetryAuthority (afterDup : Bool := false) : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let events ← IO.mkRef #[]
  let server ← IO.asTask (serveNaturalExit pair.guard events) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let closeAttempts ← IO.mkRef 0
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child-stdin-eof"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 200
    killTimeoutMs := 200
    drainTimeoutMs := 2_000
    hooks := {
      closeStdinHandle := fun handle => do
        closeAttempts.modify (· + 1)
        if (← closeAttempts.get) == 1 then
          if afterDup then discard <| fromSys "close before injected late error" (← closeWriteHandle handle)
          pure (.error Errno.io)
        else closeWriteHandle handle
    }
  }
  let managed ←
    match ← launcher.launch spec with
    | .ok managed => pure managed
    | .error error => fail s!"stdin-close child did not launch: {repr error}"
  let buffered := ByteArray.mk #[0, 255, 9, 10, 65]
  match ← managed.writeStdin buffered (flush := false) with
  | .ok () => pure ()
  | .error error => fail s!"buffered stdin write failed: {repr error}"
  match ← managed.closeStdin with
  | .error (error@(.process "close stdin" _)) =>
      expect error.cleanupRetryable "failed half-close lost retryable classification"
  | .error error => fail s!"stdin close failure changed: {repr error}"
  | .ok () => fail "injected stdin close failure reported success"
  match ← managed.writeStdin (ByteArray.empty.push 1) with
  | .error (.process "write stdin" detail) =>
      expect (detail.contains "close is pending")
        "pending stdin close did not poison later writes"
  | .error error => fail s!"pending stdin write changed: {repr error}"
  | .ok () => fail "write reopened stdin after a failed close"
  let decoy ← IO.FS.Handle.mk (runtime / "decoy.bin") .write
  decoy.write "before retry\n".toUTF8
  match ← managed.closeStdin with
  | .ok () => pure ()
  | .error error => fail s!"retained stdin close did not recover: {repr error}"
  match ← managed.closeStdin with
  | .ok () => pure ()
  | .error error => fail s!"successful stdin close was not idempotent: {repr error}"
  expectEq (← closeAttempts.get) 2
    "idempotent stdin close retried the native half-close"
  decoy.write "after retry\n".toUTF8
  decoy.flush
  expectEq (← IO.FS.readFile (runtime / "decoy.bin")) "before retry\nafter retry\n"
    "stdin retry consumed an unrelated descriptor"
  let result ←
    match ← managed.awaitChecked with
    | .ok completion => pure completion.result
    | .error error => fail s!"stdin-close child cleanup failed: {repr error}"
  expectEq result.exitCode 31 "stdin retry did not deliver EOF to the child"
  expectBytes (← IO.FS.readBinFile spec.stdoutLog) buffered
    "stdin half-close lost or duplicated buffered bytes"
  match ← managed.closeStdin with
  | .error error => expect (!error.cleanupRetryable) "completed stdin requested another retry"
  | .ok () => fail "completed child retained stdin authority"
  expectEq (← events.get).size 4 "stdin retry changed guard cleanup"
  discard <| client.close
  awaitTask server
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testStderrOpenFailureCreatesNoProcess : IO Unit := do
  let runtime ← IO.FS.createTempDir
  IO.FS.writeBinFile (runtime / "stderr.bin") (ByteArray.empty.push 1)
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--managed-child"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 100
    termTimeoutMs := 100
    killTimeoutMs := 100
    drainTimeoutMs := 100
  }
  match ← launcher.launch spec with
  | .error (.definitive (.fileSystem "create stderr log" error)) =>
      expectEq error Errno.alreadyExists "stderr CREATE_NEW failure changed errno"
  | .error error => fail s!"stderr CREATE_NEW failure changed: {repr error}"
  | .ok _ => fail "launcher spawned despite stderr CREATE_NEW failure"
  let events ← fromSys "poll unused guard" (← pollOne pair.guard 0)
  expect (!events.readable) "log-open failure emitted a guard request"
  expect (← (runtime / "stdout.bin").pathExists)
    "stdout was not opened before the failing stderr log"
  discard <| client.close
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def testLocalRootSignalUsesExclusiveWaitCustody : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["--local-wait"]
    stdin := .piped
    stdout := .null
    stderr := .null
  }
  let (stdin, child) ← child.takeStdin
  discard <| fromSys "close local test stdin" (← closeWriteHandle stdin)
  let calls ← IO.mkRef 0
  let invoke : {α : Type} → RootEffects.Operation α → IO α := fun operation =>
    match operation with
    | .kill pid => do
        calls.modify (· + 1)
        RootEffects.invoke (.kill pid)
    | .wait child => RootEffects.invoke (.wait child)
    | .poll child => RootEffects.invoke (.poll child)
  discard <| (RootEffects.signalLocal none child.pid).interpret invoke
  let observation ← match ← RootEffects.waitChecked child with
    | .ok observation => pure observation
    | .error error => fail s!"reap local signal test child: {error}"
  expectEq observation.exitCode 137 "local direct-child signal did not deliver SIGKILL"
  expectEq (← calls.get) 1 "live local authority did not issue exactly one signal"
  discard <| (RootEffects.signalLocal (some observation) child.pid).interpret invoke
  expectEq (← calls.get) 1 "reaped local authority attempted a reusable-PID signal"

def testRetainedLaunchClosesExactStdinOwner (ambiguousRegister : Bool := false) : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 2_000)
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let allowStdinClose ← IO.mkRef false
  let stdinCloseAttempts ← IO.mkRef 0
  let runtimeCloseAttempts ← IO.mkRef 0
  let launcher : Launcher := { client }
  let app ← IO.appPath
  let spec : Spec := {
    -- Exercise both failure before readiness and uncertainty after REGISTER.
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := if ambiguousRegister then app else "/bin/sh"
    command := #["/bin/sh", "-c", "exit 0"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 500
    termTimeoutMs := 100
    killTimeoutMs := 100
    drainTimeoutMs := 500
    hooks := {
      closeRuntimeDirectory := fun descriptor => do
        runtimeCloseAttempts.modify (· + 1)
        close descriptor
      closeStdinHandle := fun handle => do
        stdinCloseAttempts.modify (· + 1)
        if ← allowStdinClose.get then closeWriteHandle handle
        else pure (.error Errno.io)
    }
  }
  let server ← IO.asTask (do
    if ambiguousRegister then
      let some line ← readLine pair.guard | fail "expected REGISTER"
      discard <| parseRegisterPid line
      send pair.guard "MALFORMED\n") Task.Priority.dedicated
  let owner ←
    match ← launcher.launch spec with
    | .error (.retained _ owner) => pure owner
    | .error error =>
        fail s!"post-spawn launch failure lost retained ownership: {repr error}"
    | .ok _ => fail "failed launch unexpectedly returned a handle"
  awaitTask server

  match ← owner.close with
  | .error (error@(.process "close retained launch child stdin" detail)) =>
      expect error.cleanupRetryable "retained launch stdin was classified as terminal"
      expect (!detail.isEmpty)
        "retained launch stdin failure lost errno detail"
  | .error error =>
      fail s!"retained launch stdin failure changed: {repr error}"
  | .ok () =>
      fail "retained launch owner manufactured success with live stdin"
  expectEq (← stdinCloseAttempts.get) 2
    "retained launch did not preserve the exact failed stdin handle"
  expectEq (← runtimeCloseAttempts.get) 1
    "failed stdin settlement replayed runtime-directory cleanup"

  allowStdinClose.set true
  if ambiguousRegister then
    match ← owner.close with
    | .error (error@(.process "settle ambiguous guard registration" _)) =>
        expect (!error.cleanupRetryable) "ambiguous registration invited a blind retry"
    | .error error => fail s!"lost permanent REGISTER diagnostic: {repr error}"
    | .ok () => fail "stdin retirement fabricated a registration receipt"
    expectEq (← stdinCloseAttempts.get) 3 "ambiguous launch lost its exact stdin owner"
    expectEq (← runtimeCloseAttempts.get) 1 "directory close was retried"
    discard <| client.close
    closeIgnoringErrors pair.guard
    IO.FS.removeDirAll runtime
    return
  let firstClose ← IO.asTask owner.closeChecked Task.Priority.dedicated
  let secondClose ← IO.asTask owner.closeChecked Task.Priority.dedicated
  let first ← match ← IO.ofExcept (← IO.wait firstClose) with
    | .error error => fail s!"retained launch stdin retry did not recover: {repr error}"
    | .ok completion => pure completion
  let second ← match ← IO.ofExcept (← IO.wait secondClose) with
    | .error error => fail s!"concurrent retained launch close failed: {repr error}"
    | .ok completion => pure completion
  expectEq first.root.pid second.root.pid "concurrent retained close changed root identity"
  expectEq first.root.exitCode second.root.exitCode "concurrent retained close changed reaping result"
  expectEq first.stdout.log second.stdout.log "concurrent retained close changed stdout ownership"
  expectEq first.stderr.log second.stderr.log "concurrent retained close changed stderr ownership"
  expectEq (← stdinCloseAttempts.get) 3
    "retained launch stdin retry did not consume its exact handle"
  expectEq (← runtimeCloseAttempts.get) 1
    "retained launch recovery repeated runtime-directory cleanup"

  match ← owner.close with
  | .error error =>
      fail s!"settled retained launch close was not idempotent: {repr error}"
  | .ok () => pure ()
  expectEq (← stdinCloseAttempts.get) 3
    "idempotent retained launch close retried discharged stdin ownership"
  expectEq (← runtimeCloseAttempts.get) 1
    "idempotent retained launch close retried consumed directory ownership"
  let events ← fromSys "poll unused retained-launch guard" (← pollOne pair.guard 0)
  expect (!events.readable)
    "pre-registration retained cleanup emitted a guard request"
  discard <| client.close
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

private def optionValue : String → List String → Option String
  | _, [] => none
  | option, current :: value :: rest =>
      if current == option then some value else optionValue option (value :: rest)
  | _, [_] => none

/-- Simulate SIGKILL after the child host creates, but before it publishes, its temporary. -/
def runOrphaningChildHost (arguments : List String) : IO UInt32 := do
  let some readyPath := optionValue "--ready-file" arguments
    | pure 2
  let some markerPath := optionValue "--orphan-ready-marker" arguments
    | pure 2
  setPrivateUmask
  let temporaryPath := readyPath ++ ".tmp"
  match ← openReadyFile temporaryPath with
  | .error _ => pure 2
  | .ok descriptor =>
      match ← close descriptor with
      | .error _ => pure 2
      | .ok () =>
          -- Written only after the exact temporary was successfully created
          -- and closed, so the parent test cannot pass vacuously because this
          -- child mode failed to run or parsed the wrong invocation.
          try
            IO.FS.writeFile markerPath temporaryPath
            pure (UInt32.ofNat childHostGateFailureExitCode)
          catch _ =>
            pure 2

def testRetainedLaunchRemovesOrphanReadyTemporary : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "orphan-ready socketpair" (← socketPair 0 2_000)
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let marker := runtime / "orphan-ready-created.marker"
  let launcher : Launcher := { client }
  let spec : Spec := {
    environmentPolicy := fixtureEnvironmentPolicy,
    childHost := app
    command := #[app.toString, "--orphan-ready-temporary",
      "--orphan-ready-marker", marker.toString]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 500
    termTimeoutMs := 100
    killTimeoutMs := 100
    drainTimeoutMs := 500
  }
  let owner ←
    match ← launcher.launch spec with
    | .error (.retained _ owner) => pure owner
    | .error error =>
        fail s!"orphan-ready launch lost retained ownership: {repr error}"
    | .ok _ => fail "orphaning child host unexpectedly completed launch"
  match ← owner.close with
  | .error error =>
      fail s!"orphan-ready retained owner did not close: {repr error}"
  | .ok () => pure ()
  expect (← marker.pathExists)
    "orphan-ready child did not prove temporary creation"
  let createdTemporary ← IO.FS.readFile marker
  let some nonce := (createdTemporary.dropPrefix? (runtime.toString ++ "/.child-host-")).bind
      (·.dropSuffix? ".ready.tmp")
    | fail "orphan-ready child marker did not identify its managed temporary"
  expect (nonce.utf8ByteSize == 32 && nonce.all (fun c : Char => "0123456789abcdef".contains c))
    "ready filename must contain 32 lowercase hex digits"
  expect (!(← (System.FilePath.mk createdTemporary).pathExists))
    "retained launch cleanup left the exact temporary proven by the child marker"
  let entries ← runtime.readDir
  let orphanRemains := entries.any fun entry =>
    entry.fileName.startsWith ".child-host-" &&
      entry.fileName.endsWith ".ready.tmp"
  expect (!orphanRemains)
    "retained launch cleanup left the child-host ready temporary"
  let events ← fromSys "poll orphan-ready guard" (← pollOne pair.guard 0)
  expect (!events.readable)
    "pre-registration orphan-ready cleanup emitted a guard request"
  discard <| client.close
  closeIgnoringErrors pair.guard
  IO.FS.removeDirAll runtime

def runTests : IO Unit := do
  testEnvironmentReplacement
  testCommandAndInvocationEdges
  testReadyParserEdges
  testDefinitiveRegisterRejectionKeepsWorkloadGated
  testAwaitWaitsForRegistrationAndPumpCleanup
  if System.Platform.isLinux then testRealChildKernelArgv
  testRealLaunchAndRawPumps
  testTransientNixEnvironmentIsFilteredAtSpawn
  testTerminationReapsRootDuringGroupProof
  if System.Platform.isLinux then testGroupRevivalRetainsCustodyUntilRootReaped
  testRemainedAliveRetainsRetryAuthority
  testSinkFailureContainsAfterPersisting
  testFailedReleaseRetiresLocalOwners false
  testFailedReleaseRetiresLocalOwners true
  testTryAwaitResumesAfterDrainTimeout
  testRuntimeDirectoryCloseErrorIsOneShot
  testPostExitStdinCloseFailureIsRetryable
  testCloseStdinFailureRetainsRetryAuthority
  testCloseStdinFailureRetainsRetryAuthority true
  testStderrOpenFailureCreatesNoProcess
  testRetainedLaunchClosesExactStdinOwner
  testRetainedLaunchClosesExactStdinOwner true
  testLocalRootSignalUsesExclusiveWaitCustody
  testRetainedLaunchRemovesOrphanReadyTemporary
  IO.println "Managed-process tests passed"

end Process.Test.Managed

/-- The test binary doubles as both the real child-host and its managed child. -/
public def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | "child-host" :: _ =>
      if arguments.contains "--orphan-ready-temporary" then
        Process.Test.Managed.runOrphaningChildHost arguments
      else
        ProcessGuard.run arguments
  | ["--managed-child"] => Process.Test.Managed.runManagedChild
  | ["--managed-child-slow"] => Process.Test.Managed.runManagedChild true
  | ["--local-wait"] => IO.sleep 30_000 *> pure 99
  | ["--managed-child-stdin-eof"] => Process.Test.Managed.runStdinEofChild
  | ["--managed-child-group-revival", parentGroup] =>
      match parentGroup.toNat? with
      | some group => Process.Test.Managed.runGroupRevivalChild (UInt32.ofNat group)
      | none => pure 2
  | ["--managed-child-nix-environment"] =>
      Process.Test.Managed.runNixEnvironmentProbeChild
  | ["--managed-child-marker", marker] =>
      Process.Test.Managed.runGatedMarkerChild marker
  | "--managed-child-argv" :: _ =>
      Process.Test.Managed.runArgvProbeChild
  | [] => Process.Test.Managed.runTests *> pure 0
  | _ => IO.eprintln s!"unexpected managed-process test arguments: {arguments}" *> pure 2
