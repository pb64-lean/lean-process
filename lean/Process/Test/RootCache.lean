import Process.Managed
import ProcessGuard.App

namespace Process.Test.RootCache

open ProcessGuard ProcessGuard.Posix Process.Managed

private def fail (message : String) : IO α := throw (IO.userError message)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do fail message

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label}: {strerror error}"

private partial def readLine (descriptor : Fd) (pending : ByteArray := ByteArray.empty) : IO String := do
  match ← read descriptor 1 with
  | .error error =>
      if error == Errno.interrupted then readLine descriptor pending
      else fail s!"guard read: {strerror error}"
  | .ok bytes =>
      if bytes.isEmpty then fail "guard channel closed before settlement"
      else if bytes[0]! == 10 then
        match String.fromUTF8? pending with
        | some line => pure line
        | none => fail "non-UTF-8 guard request"
      else readLine descriptor (pending.push bytes[0]!)

private def send (descriptor : Fd) (line : String) : IO Unit := do
  discard <| fromSys "guard write" (← writeAll descriptor line.toUTF8)

private def request (descriptor : Fd) (events : IO.Ref (Array String)) : IO String := do
  let line ← readLine descriptor
  events.modify (·.push line)
  pure line

private partial def settle (descriptor pinned : Fd) (events : IO.Ref (Array String))
    (killed : Bool := false) : IO Unit := do
  let line ← request descriptor events
  if line == "SIGNAL 17 KILL" then
    expect (!killed) "containment repeated KILL after sharing root settlement"
    discard <| fromSys "KILL original pidfd group" (← signalPidfdGroup pinned .kill)
    send descriptor "OK\n"
    settle descriptor pinned events true
  else
    expect (line == "RELEASE 17") s!"unexpected containment request: {line}"
    expect killed "TERM-ignoring child was released without KILL"
    let alive ← fromSys "original pidfd group liveness" (← pidfdGroupIsAlive pinned)
    send descriptor (if alive then "OK 1\n" else "OK 0\n")
    if alive then settle descriptor pinned events true

private def serve (descriptor : Fd) (events : IO.Ref (Array String))
    (pid : IO.Ref UInt32) (pin : IO.Ref (Option Fd)) : IO Unit := do
  let line ← request descriptor events
  let ["REGISTER", number] := line.splitOn " " | fail s!"expected REGISTER, got {line}"
  let some number := number.toNat? | fail "REGISTER PID is not decimal"
  pid.set (UInt32.ofNat number)
  let pinned ← fromSys "pin registered group" (← openProcessGroupLeader (UInt32.ofNat number))
  pin.set (some pinned)
  send descriptor "OK REGISTERED 17\n"
  expect ((← request descriptor events) == "CONFIRM 17") "custody was not confirmed"
  send descriptor "OK\n"
  expect ((← request descriptor events) == "SIGNAL 17 TERM") "pump containment did not begin with TERM"
  discard <| fromSys "TERM original pidfd group" (← signalPidfdGroup pinned .term)
  send descriptor "OK\n"
  settle descriptor pinned events

private partial def waitTask (label : String) (task : Task (Except IO.Error α))
    (remaining : Nat := 5_000) : IO α := do
  if ← IO.hasFinished task then IO.ofExcept (← IO.wait task)
  else if remaining == 0 then fail s!"timed out waiting for {label}"
  else
    IO.sleep 1
    waitTask label task (remaining - 1)

private def waitPromise (promise : IO.Promise Unit) : IO Unit := do
  let some () ← IO.wait promise.result? | fail "synchronization promise was dropped"

private def expectPumpError (result : Except Error Result) : IO Unit :=
  match result with
  | .error (.pump .stdout detail) =>
      expect (detail.contains "sink failed after log write") "pump error lost its persisted-output classification"
  | .error error => fail s!"shared root observation replaced the pump error: {repr error}"
  | .ok _ => fail "pump failure reported success"

def runChild : IO UInt32 := do
  discard <| fromSys "install child TERM handler" (← Signals.install)
  let stdout ← IO.getStdout
  stdout.write "term-handler-installed\n".toUTF8
  stdout.flush
  IO.sleep 30_000
  pure 91

def runTest : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 3_000)
  let events ← IO.mkRef #[]
  let pid ← IO.mkRef 0
  let pin ← IO.mkRef none
  let sinkEntered ← IO.Promise.new
  let releaseSink ← IO.Promise.new
  let awaitEntered ← IO.Promise.new
  let stdinCloses ← IO.mkRef 0
  let server ← IO.asTask (serve pair.guard events pid pin) Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let spec : Spec := {
    childHost := app
    command := #[app.toString, "--ignore-term"]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    termTimeoutMs := 100
    killTimeoutMs := 1_000
    drainTimeoutMs := 2_000
    stdoutSink := some fun _ => do
      sinkEntered.resolve ()
      waitPromise releaseSink
      throw (IO.userError "root-cache concurrent sink failure")
    hooks := { closeStdinHandle := fun handle => do
      stdinCloses.modify (· + 1)
      closeWriteHandle handle }
  }
  try
    let managed ← match ← ({ client } : Launcher).launch spec with
      | .ok handle => pure handle
      | .error error => fail s!"TERM-ignoring child launch failed: {repr error}"
    waitPromise sinkEntered
    let awaiting ← IO.asTask (do
      awaitEntered.resolve ()
      managed.await) Task.Priority.dedicated
    waitPromise awaitEntered
    IO.sleep 100
    expect (!(← IO.hasFinished awaiting)) "await completed before the live child was contained"
    releaseSink.resolve ()
    expectPumpError (← waitTask "concurrent await and pump containment" awaiting)
    waitTask "guard settlement" server
    expectPumpError (← managed.await)
    expect ((← stdinCloses.get) == 1) "shared root cleanup closed the child handle more than once"
    let actualPid ← pid.get
    match ← waitPidNoHang actualPid with
    | .error error => expect (error == Errno.noChild) "root retirement returned an unexpected wait error"
    | .ok _ => fail "successful root retirement left a waitable child"
    let recorded ← events.get
    expect ((recorded.filter (· == "SIGNAL 17 TERM")).size == 1) "TERM was not issued exactly once"
    expect ((recorded.filter (· == "SIGNAL 17 KILL")).size == 1) "KILL was not issued exactly once"
    expect (recorded.any (· == "RELEASE 17")) "containment never established group absence"
    expect ((← IO.FS.readBinFile spec.stdoutLog) == "term-handler-installed\n".toUTF8)
      "sink failure lost persisted child output"
  finally
    releaseSink.resolve ()
    match ← pin.get with
    | none => pure ()
    | some pinned =>
      discard <| signalPidfdGroup pinned .kill
      discard <| close pinned
    discard <| client.close
    discard <| close pair.guard
    IO.FS.removeDirAll runtime
  IO.println "Shared root-cache concurrency test passed"

end Process.Test.RootCache

def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | "child-host" :: _ => ProcessGuard.run arguments
  | ["--ignore-term"] => Process.Test.RootCache.runChild
  | [] => Process.Test.RootCache.runTest *> pure 0
  | _ => pure 2
