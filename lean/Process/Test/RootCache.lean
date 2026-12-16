module

import all Process.Managed
import ProcessGuard.App

namespace Process.Test.RootCache

open ProcessGuard ProcessGuard.Posix Process.Managed

@[extern "test_attach"] private opaque attach (pid : UInt32) : IO Bool
@[extern "test_pending_stop"] private opaque pendingStop (pid : UInt32) : IO Bool
@[extern "test_detach"] private opaque detach (pid : UInt32) : IO Bool
@[extern "test_tid"] private opaque threadId : IO UInt32
@[extern "test_interrupt_wait"] private opaque interruptWait (tid : UInt32) : IO Bool
@[extern "test_interruption_seen"] private opaque interruptionSeen : IO Bool
@[extern "test_subreaper"] private opaque subreaper : IO Bool
@[extern "test_blocked_syscall"] private opaque blockedSyscall (tid : UInt32) (waiting : Bool) : IO Bool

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
    (dropRelease : Bool) (killed : Bool := false) : IO Unit := do
  let line ← request descriptor events
  if line == "SIGNAL 17 KILL" then
    expect (!killed) "containment repeated KILL after sharing root settlement"
    discard <| fromSys "KILL original pidfd group" (← signalPidfdGroup pinned .kill)
    send descriptor "OK\n"
    settle descriptor pinned events dropRelease true
  else
    expect (line == "RELEASE 17") s!"unexpected containment request: {line}"
    expect killed "TERM-ignoring child was released without KILL"
    if dropRelease then return
    let alive ← fromSys "original pidfd group liveness" (← pidfdGroupIsAlive pinned)
    send descriptor (if alive then "OK 1\n" else "OK 0\n")
    if alive then settle descriptor pinned events dropRelease true

private def confirm (descriptor : Fd) (events : IO.Ref (Array String))
    (pid : IO.Ref UInt32) (pin : IO.Ref (Option Fd)) : IO Fd := do
  let line ← request descriptor events
  let ["REGISTER", number] := line.splitOn " " | fail s!"expected REGISTER, got {line}"
  let some number := number.toNat? | fail "REGISTER PID is not decimal"
  pid.set (UInt32.ofNat number)
  let pinned ← fromSys "pin registered group" (← openProcessGroupLeader (UInt32.ofNat number))
  pin.set (some pinned)
  send descriptor "OK REGISTERED 17\n"
  expect ((← request descriptor events) == "CONFIRM 17") "custody was not confirmed"
  send descriptor "OK\n"
  pure pinned

private def serve (descriptor : Fd) (events : IO.Ref (Array String))
    (pid : IO.Ref UInt32) (pin : IO.Ref (Option Fd)) (dropRelease : Bool) : IO Unit := do
  let pinned ← confirm descriptor events pid pin
  expect ((← request descriptor events) == "SIGNAL 17 TERM") "containment did not begin with TERM"
  discard <| fromSys "TERM original pidfd group" (← signalPidfdGroup pinned .term)
  send descriptor "OK\n"
  settle descriptor pinned events dropRelease

private partial def waitTask (label : String) (task : Task (Except IO.Error α))
    (remaining : Nat := 5_000) : IO α := do
  if ← IO.hasFinished task then IO.ofExcept (← IO.wait task)
  else if remaining == 0 then fail s!"timed out waiting for {label}"
  else
    IO.sleep 1
    waitTask label task (remaining - 1)

private def waitPromise (promise : IO.Promise Unit) : IO Unit := do
  let some () ← IO.wait promise.result? | fail "synchronization promise was dropped"

private def expectPumpError (result : Except Error α) : IO Unit :=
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

private def waitForRootWait (managed : Handle) : IO Unit := do
  for _ in [:2_000] do
    if (← managed.rootExitObserved.tryAtomically get).isNone then return
    IO.sleep 1
  fail "awaitChecked never acquired the root observation lock"

private def testTerminateAfterDisconnect (managed : Handle) : IO Unit := do
  -- Only the pump observes the exit. Its RELEASE loses the guard connection.
  expectPumpError (← waitTask "pump containment" managed.stdoutPump.task)
  let .live ← managed.operation.atomically get | fail "pump settled the operation"
  let some root ← managed.rootExitObserved.atomically get | fail "pump did not reap the root"
  expect (root.exitCode == 137) "pump lost the KILLed root's exit"
  managed.child.atomically do
    let terminating ← IO.asTask managed.terminate Task.Priority.dedicated
    match ← waitTask "termination after disconnected RELEASE" terminating with
    | .error (error@(.process "close exited child stdin" _)) =>
        expect error.cleanupRetryable "failed SIGNAL hid pending stdin retirement"
    | result => fail s!"expected pending stdin after guard loss, got {repr result}"
  match ← managed.terminate with
  | .error (.registrar (.guard (.signal .kill) .closed)) => pure ()
  | result => fail s!"termination lost the post-exit guard error: {repr result}"
  expect (← managed.child.atomically get).isNone "failed SIGNAL retained child ownership"
  for fd in [managed.stdoutLog, managed.stderrLog, managed.runtimeDirectory.descriptor] do
    expect (← statDescriptor fd).toOption.isNone "failed SIGNAL stranded a local descriptor"

private inductive Scenario where
  | terminateDuringAwait
  | pumpDuringAwait
  | terminateAfterDisconnect
deriving BEq

private def testRootObservation (scenario : Scenario) : IO Unit := do
  let failSink := scenario != .terminateDuringAwait
  let dropRelease := scenario == .terminateAfterDisconnect
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 3_000)
  let events ← IO.mkRef #[]
  let pid ← IO.mkRef 0
  let pin ← IO.mkRef none
  let sinkEntered ← IO.Promise.new
  let releaseSink ← IO.Promise.new
  let stdinCloses ← IO.mkRef 0
  let server ← IO.asTask (do
    try serve pair.guard events pid pin dropRelease
    finally discard <| close pair.guard) Task.Priority.dedicated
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
      if failSink then throw (IO.userError "root-cache concurrent sink failure")
    hooks := { closeStdinHandle := fun handle => do
      stdinCloses.modify (· + 1)
      closeWriteHandle handle }
  }
  try
    let managed ← match ← ({ client } : Launcher).launch spec with
      | .ok handle => pure handle
      | .error error => fail s!"TERM-ignoring child launch failed: {repr error}"
    waitPromise sinkEntered
    -- The child cell can be briefly unavailable during stdin transfer.
    -- Polling must yield immediately without tying up the operation lock.
    managed.child.atomically do
      let polling ← IO.asTask managed.tryAwaitChecked Task.Priority.dedicated
      match ← waitTask "poll during stdin contention" polling with
      | .ok none => pure ()
      | .error error => fail s!"poll with busy stdin failed: {repr error}"
      | .ok (some _) => fail "poll completed a live child"
    if dropRelease then
      releaseSink.resolve ()
      testTerminateAfterDisconnect managed
    else
      let awaiting ← IO.asTask managed.awaitChecked Task.Priority.dedicated
      waitForRootWait managed
      expect (!(← IO.hasFinished awaiting)) "await completed before the live child was contained"
      releaseSink.resolve ()
      if failSink then
        expectPumpError (← waitTask "concurrent await and pump containment" awaiting)
        expectPumpError (← managed.awaitChecked)
      else
        let terminating ← IO.asTask managed.terminateChecked Task.Priority.dedicated
        match ← waitTask "termination during blocking await" terminating with
        | .error error => fail s!"concurrent termination failed: {repr error}"
        | .ok completion =>
            expect (completion.result.exitCode == 137) "termination did not reap the KILLed child"
        match ← waitTask "waiter after termination" awaiting with
        | .error (.process "await" "managed process was already completed") => pure ()
        | .error error => fail s!"concurrent await lost cached settlement: {repr error}"
        | .ok _ => fail "concurrent callers both claimed completion"
    waitTask "guard settlement" server
    expect ((← stdinCloses.get) == 1) "shared root cleanup closed the child handle more than once"
    let actualPid ← pid.get
    match ← waitPidNoHang actualPid with
    | .error error => expect (error == Errno.noChild) "root retirement returned an unexpected wait error"
    | .ok _ => fail "successful root retirement left a waitable child"
    let recorded ← events.get
    expect ((recorded.filter (· == "SIGNAL 17 TERM")).size == 1) "TERM was not issued exactly once"
    expect ((recorded.filter (· == "SIGNAL 17 KILL")).size == 1) "KILL was not issued exactly once"
    expect (recorded.any (· == "RELEASE 17")) "containment never requested RELEASE"
    expect ((← IO.FS.readBinFile spec.stdoutLog) == "term-handler-installed\n".toUTF8)
      "concurrent cleanup lost persisted child output"
  finally
    releaseSink.resolve ()
    match ← pin.get with
    | none => pure ()
    | some pinned =>
      discard <| signalPidfdGroup pinned .kill
      discard <| close pinned
    discard <| client.close
    IO.FS.removeDirAll runtime

def runUntilReleased : IO UInt32 := do
  for _ in [:5_000] do
    if ← System.FilePath.pathExists "exit" then return 23
    IO.sleep 1
  pure 92

def runWithDescendant : IO UInt32 := do
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--hold-stdin"] }
  IO.FS.writeFile "descendant" (toString child.pid)
  runUntilReleased

private def descendantPid (runtime : System.FilePath) : IO UInt32 := do
  for _ in [:2_000] do
    if ← (runtime / "descendant").pathExists then
      if let some pid := (← IO.FS.readFile (runtime / "descendant")).toNat? then
        return UInt32.ofNat pid
    IO.sleep 1
  fail "descendant never started"

private def withChild (mode : String) (retry : Bool)
    (test : Handle → System.FilePath → IO Unit) : IO Unit := do
  let runtime ← IO.FS.createTempDir
  let pair ← fromSys "socketpair" (← socketPair 0 3_000)
  let events ← IO.mkRef #[]
  let pid ← IO.mkRef 0
  let pin ← IO.mkRef none
  let server ← IO.asTask (do
    let pinned ← confirm pair.guard events pid pin
    for attempt in [:(if retry then 2 else 1)] do
      expect ((← request pair.guard events) == "SIGNAL 17 KILL") "expected KILL after root exit"
      if mode == "--descendant" then
        -- This test process is a subreaper. The root has exited, so reap only
        -- its orphan after delivering a real KILL to the original group.
        let orphan ← descendantPid runtime
        discard <| fromSys "signal descendant" (← signalPidfdGroup pinned .kill)
        let some status ← fromSys "reap descendant" (← waitPidOnce orphan true)
          | fail "descendant did not exit"
        expect (waitStatusExitCode status == 137) "descendant was not killed"
        expect (!(← fromSys "group liveness" (← pidfdGroupIsAlive pinned))) "group survived KILL"
      send pair.guard "OK\n"
      expect ((← request pair.guard events) == "RELEASE 17") "missing RELEASE after root exit"
      if retry && attempt == 0 then
        IO.sleep 20 -- Exhaust the first KILL budget with custody still live.
        send pair.guard "OK 1\n"
      else send pair.guard "OK 0\n") Task.Priority.dedicated
  let client ← Process.Guard.Client.Client.ofDescriptor pair.child
  let app ← IO.appPath
  let spec : Spec := {
    childHost := app
    command := #[app.toString, mode]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout.bin"
    stderrLog := runtime / "stderr.bin"
    startupTimeoutMs := 2_000
    killTimeoutMs := if retry then 10 else 2_000
    drainTimeoutMs := 1_000
  }
  try
    let managed ← match ← ({ client } : Launcher).launch spec with
      | .ok handle => pure handle
      | .error error => fail s!"natural-exit launch failed: {repr error}"
    try test managed runtime
    catch error =>
      if let some pinned ← pin.get then discard <| signalPidfdGroup pinned .kill
      discard <| managed.waitRoot
      throw error
    waitTask "natural-exit guard settlement" server
    match ← waitPidNoHang (← pid.get) with
    | .error error => expect (error == Errno.noChild) "unexpected wait error after reap"
    | .ok _ => fail "root is still waitable after settlement"
    let state ← managed.snapshot
    expect (state.phase == .closed && state.guardCustodyReleased && !state.uncertain)
      "natural exit did not complete custody cleanup"
  finally
    if let some pinned ← pin.get then discard <| close pinned
    discard <| client.close
    discard <| close pair.guard
    IO.FS.removeDirAll runtime

private def withNaturalExit (retry : Bool) (test : Handle → IO Unit → IO Unit) : IO Unit :=
  withChild "--exit-on-marker" retry fun managed runtime =>
    test managed do
      IO.FS.writeFile (runtime / "exit") ""
      match ← managed.waitRoot with
      | .error error => fail s!"natural root wait failed: {repr error}"
      | .ok root => expect (root.exitCode == 23) "unexpected natural exit"

private def fillPipe (writer : Fd) : IO Unit := do
  let bytes := ByteArray.mk (Array.replicate 4096 65)
  repeat
    match ← Native.writeRaw writer bytes 0 4096 with
    | .ok n => expect (n > 0) "no progress filling stdin"
    | .error error =>
      if error == Errno.tryAgain then break
      if error != Errno.interrupted then fail s!"fill stdin: {strerror error}"
  match ← Native.writeRaw writer bytes 0 1 with
  | .error error => expect (error == Errno.tryAgain) "stdin failed before becoming full"
  | .ok _ => fail "stdin still had room for buffered data"

private def withFullStdin (retry : Bool) (test : Handle → Fd → IO Unit) :
    IO Unit := withNaturalExit retry fun managed publish => do
  -- Keep a reader alive exactly as a descendant inheriting fd 0 would.
  let path := s!"/proc/{managed.registration.processGroup.value}/fd/0"
  let flags := Constants.oCloexec ||| Constants.oNonblock
  let reader ← fromSys "retain stdin reader" (← Native.openRaw path (flags ||| Constants.oRdonly) 0)
  try
    match ← managed.writeStdin "x".toUTF8 (flush := false) with
    | .error error => fail s!"could not buffer stdin: {repr error}"
    | .ok () => pure ()
    publish
    match ← read reader 1 with
    | .error error => expect (error == Errno.tryAgain) "could not verify buffered stdin"
    | .ok _ => fail "stdin byte did not remain buffered"
    -- An independent open keeps the managed writer blocking. The gate byte
    -- has been consumed and the reaped root can no longer drain the pipe.
    let writer ← fromSys "open stdin writer"
      (← Native.openRaw s!"/proc/self/fd/{reader}" (flags ||| Constants.oWronly) 0)
    try fillPipe writer finally discard <| close writer
    test managed reader
  finally
    -- Even on timeout let a blocked writer or flush complete.
    discard <| read reader 1_048_576
    discard <| close reader

private def testFullStdin : IO Unit :=
  withFullStdin true fun managed reader => do
    let awaiting ← IO.asTask managed.awaitChecked Task.Priority.dedicated
    match ← waitTask "post-exit cleanup with full stdin" awaiting with
    | .error (.registrar (.remainedAlive _)) => pure ()
    | .error error => fail s!"lost retryable custody: {repr error}"
    | .ok _ => fail "live group reported success"
    let retry ← IO.asTask managed.terminateChecked Task.Priority.dedicated
    match ← waitTask "termination retry with full stdin" retry with
    | .error error => fail s!"full stdin prevented cleanup: {repr error}"
    | .ok completion => expect (completion.result.exitCode == 23) "retry lost root observation"
    repeat
      let bytes ← fromSys "drain stdin to EOF" (← read reader 4096)
      if bytes.isEmpty then break
      expect (bytes.data.all (· == 65)) "cleanup flushed the buffered byte"

private def testBlockedWriter (poll : Bool) : IO Unit :=
  withFullStdin false fun managed reader => do
    let writer ← IO.asTask (managed.writeStdin "y".toUTF8) Task.Priority.dedicated
    for _ in [:2_000] do
      if (← managed.stdinLock.tryAtomically get).isNone then break
      IO.sleep 1
    expect (← managed.stdinLock.tryAtomically get).isNone "writer did not acquire the stdin mutex"
    let settle : IO (Except Error (Option Result)) := do
      if poll then managed.tryAwait else pure ((← managed.await).map some)
    let awaiting ← IO.asTask settle Task.Priority.dedicated
    match ← waitTask "post-exit cleanup with blocked writer" awaiting with
    | .error (error@(.process "close exited child stdin" "stdin is busy")) =>
        expect error.cleanupRetryable "blocked writer lost stdin retry ownership"
    | .error error => fail s!"blocked writer prevented cleanup: {repr error}"
    | .ok none => fail "poll ignored the cached root exit"
    | .ok (some _) => fail "cleanup completed with a blocked writer"
    -- Simulate a descendant that holds the pipe open until KILL and RELEASE.
    expect (← managed.snapshot).guardCustodyReleased "blocked writer prevented KILL and RELEASE"
    expect (!(← IO.hasFinished writer)) "stdin writer finished before guard settlement"
    discard <| fromSys "unblock stdin writer" (← read reader 1_048_576)
    match ← waitTask "blocked stdin writer" writer with
    | .error error => fail s!"stdin writer failed: {repr error}"
    | .ok () => pure ()
    let retry ← IO.asTask settle Task.Priority.dedicated
    match ← waitTask "post-exit retry after unblocking stdin" retry with
    | .error error => fail s!"stdin retry failed: {repr error}"
    | .ok none => fail "retry ignored the cached root exit"
    | .ok (some result) => expect (result.exitCode == 23) "cleanup lost the cached root exit"

private def testInterruptedWaiter : IO Unit := withNaturalExit true fun managed publish => do
  publish
  let .live ← managed.operation.atomically get | fail "root publication settled the operation"
  -- The failed waiter reports its error after a second waiter published.
  let interrupted := Error.process "wait for retained launch child" "interrupted"
  expect (← managed.noteWaitFailure interrupted).cleanupRetryable
    "a superseded wait error hid the published root"
  expect (!(← managed.snapshot).uncertain) "a superseded wait error froze cleanup"
  match ← managed.await with
  | .error (.registrar (.remainedAlive _)) => pure ()
  | result => fail s!"expected retained custody, got {repr result}"
  expect (← managed.noteWaitFailure interrupted).cleanupRetryable
    "a superseded wait error hid retained cleanup"
  match ← managed.awaitChecked with
  | .error error => fail s!"cleanup after a superseded wait error failed: {repr error}"
  | .ok completion => expect (completion.result.exitCode == 23) "published exit was lost"

private def waitUntil (label : String) (check : IO Bool) : IO Unit := do
  for _ in [:2_000] do
    if ← check then return
    IO.sleep 1
  fail s!"timed out waiting for {label}"

private def startBlocked (waiting : Bool) (action : IO α) :
    IO (UInt32 × Task (Except IO.Error α)) := do
  let started ← IO.Promise.new
  let task ← IO.asTask (do
    started.resolve (← threadId)
    action) Task.Priority.dedicated
  let some tid ← IO.wait started.result? | fail "worker did not start"
  waitUntil (if waiting then "waitpid" else "blocked pipe write") (blockedSyscall tid waiting)
  pure (tid, task)

private def checkExit (result : Except Error Result) : IO Unit :=
  match result with
  | .ok result => expect (result.exitCode == 23) s!"wrong terminal exit {result.exitCode}"
  | .error error => fail s!"settlement failed: {repr error}"

/-- The writer is in write(2) before the root is allowed to exit. The only
remaining pipe reader is a real non-reading descendant in the pinned group. -/
private def testUncachedExit (poll flushClose : Bool) : IO Unit :=
  withChild "--descendant" false fun managed runtime => do
    let orphan ← descendantPid runtime
    let flags := Constants.oCloexec ||| Constants.oNonblock ||| Constants.oWronly
    if let .error error ← managed.writeStdin "x".toUTF8 (flush := false) then
      fail s!"buffer stdin: {repr error}"
    let fd ← fromSys "open descendant pipe" (← Native.openRaw s!"/proc/{orphan}/fd/0" flags 0)
    try fillPipe fd finally discard <| close fd
    let (_, writer) ← startBlocked false
      (if flushClose then managed.closeStdin else managed.writeStdin "y".toUTF8)
    expect (← managed.rootExitObserved.atomically get).isNone "unexpected cached observation"
    IO.FS.writeFile (runtime / "exit") ""
    let awaiting ← IO.asTask (do
      if !poll then return ← managed.await
      repeat
        match ← managed.tryAwait with
        | .ok none => IO.sleep 1
        | .ok (some result) => return .ok result
        | .error error => return .error error) Task.Priority.dedicated
    let result ← waitTask "uncached exit with blocked stdin" awaiting
    match ← waitTask "writer after descendant death" writer with
    | .error (.process action _) =>
        expect (action == if flushClose then "close stdin" else "write stdin") "unexpected stdin error"
    | _ => fail "blocked stdin did not report the loss of its reader"
    match result with
    | .error (.process "close exited child stdin" "stdin is busy") => checkExit (← managed.await)
    | _ => checkExit result
    expect (← managed.child.atomically get).isNone "stdin owner survived settlement"

def runTraced : IO UInt32 := do
  IO.FS.writeFile "trace-ready" ""
  runUntilReleased

private def testTracedStop (poll : Bool) : IO Unit :=
  withChild "--trace-stop" false fun managed runtime => do
    let pid := managed.registration.processGroup.value
    waitUntil "workload exec" (runtime / "trace-ready").pathExists
    -- Attach to the process leader. Lean runs main on a worker thread.
    expect (← attach pid) "could not attach to the managed root"
    waitUntil "pending ptrace stop" (pendingStop pid)
    if poll then
      match ← managed.tryAwait with
      | .ok none => pure ()
      | other => fail s!"poll treated a traced stop as terminal: {repr other}"
      expect (!(← pendingStop pid)) "poll did not consume a pending traced stop"
      expect (← managed.rootExitObserved.atomically get).isNone "cached stopped child"
    -- A blocking wait must consume the stop and sleep again. In the poll
    -- case there is no pending stop left for the blocking waiter.
    let (tid, waiter) ← startBlocked true managed.await
    waitUntil "consumption of ptrace stop" (do pure (!(← pendingStop pid)))
    waitUntil "waitpid after ptrace stop" (blockedSyscall tid true)
    expect (← detach pid) "could not resume traced child"
    IO.FS.writeFile (runtime / "exit") ""
    checkExit (← waitTask "traced child terminal exit" waiter)

private def testUncontendedInterrupt : IO Unit :=
  withChild "--exit-on-marker" false fun managed runtime => do
    let (tid, waiter) ← startBlocked true managed.await
    expect (← interruptWait tid) "could not interrupt the waiting thread"
    waitUntil "delivery of SIGUSR1" interruptionSeen
    waitUntil "waitpid retry" (blockedSyscall tid true)
    expect (!(← managed.snapshot).uncertain) "an interrupted wait poisoned custody"
    IO.FS.writeFile (runtime / "exit") ""
    checkExit (← waitTask "interrupted waiter" waiter)

def runTest : IO Unit := do
  expect (← subreaper) "install test subreaper"
  testUncachedExit false false
  testUncachedExit true false
  testUncachedExit false true
  testTracedStop false
  testTracedStop true
  testUncontendedInterrupt
  testRootObservation .terminateDuringAwait
  testRootObservation .pumpDuringAwait
  testRootObservation .terminateAfterDisconnect
  testFullStdin
  testBlockedWriter false
  testBlockedWriter true
  testInterruptedWaiter
  IO.println "Shared root-cache concurrency tests passed"

end Process.Test.RootCache

public def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | "child-host" :: _ => ProcessGuard.run arguments
  | ["--ignore-term"] => Process.Test.RootCache.runChild
  | ["--trace-stop"] => Process.Test.RootCache.runTraced
  | ["--descendant"] => Process.Test.RootCache.runWithDescendant
  | ["--hold-stdin"] => IO.sleep 30_000 *> pure 94
  | ["--exit-on-marker"] => Process.Test.RootCache.runUntilReleased
  | [] => Process.Test.RootCache.runTest *> pure 0
  | _ => pure 2
