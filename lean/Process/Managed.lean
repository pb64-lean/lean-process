module

public import Process.Model.Managed
import all Process.Model.Managed
import all Process.Model.GuardedGroup
public import Process.Guard.Registration
public import ProcessGuard.ChildHost
public import ProcessGuard.Posix
public import Std.Internal.UV.System
public import Std.Sync.Mutex

public section

/-!
# Managed child launcher

The launcher creates both logs before spawning, runs byte-preserving pumps,
strictly authenticates child-host readiness, registers guard custody before
releasing the one-byte gate, and exposes only proof-state-checked await and
terminate operations.
-/

namespace Process.Managed

open ProcessGuard
open ProcessGuard.Posix
open Process.Guard.Registration
open Process.Model.Managed

def defaultStartupTimeoutMs : Nat := 10_000
def defaultTermTimeoutMs : Nat := 5_000
def defaultKillTimeoutMs : Nat := 5_000
def defaultDrainTimeoutMs : Nat := 5_000
def readyPollIntervalMs : Nat := 10
def maximumReadyBytes : Nat := 128
def pumpChunkBytes : Nat := 32 * 1_024

inductive OutputStream where
  | stdout
  | stderr
deriving BEq, DecidableEq, Repr

inductive Error where
  | commandRequired
  | blankArgv0
  | commandContainsNul (index : Nat)
  | invalidEnvironmentName (name : String)
  | environmentContainsNul (name : String)
  | invalidTimeout (name : String) (milliseconds : Nat)
  | invalidPath (name path detail : String)
  | executableUnavailable (path : String)
  | fileSystem (action : String) (error : Errno)
  | process (action detail : String)
  | childExitedBeforeReady (exitCode : UInt32)
  | startupTimedOut (milliseconds : Nat)
  | malformedReady (detail : String)
  | readyPidMismatch (expected observed : UInt32)
  | registrar (error : Guard.Registration.Error)
  | pump (stream : OutputStream) (detail : String)
  | pumpDrainTimedOut (milliseconds : Nat)
  | invariantViolation (phase : Phase) (command : Model.Managed.Command)
deriving Repr

namespace Error

/--
Errors for which this exact Handle still owns a safe continuation.  All other
errors are stable uncertainty/terminal outcomes and must not be blindly
retried by higher-level exactly-once wrappers.
-/
def cleanupRetryable : Error → Bool
  | .registrar (.remainedAlive _) => true
  | .pumpDrainTimedOut _ => true
  | .process "close exited child stdin" _ => true
  | _ => false

end Error

abbrev Sink := ByteArray → IO Unit

/--
Narrow syscall seams used by deterministic resource-failure tests. Production
uses the real operations. Runtime-directory close is a one-shot numeric-fd
operation: invocation consumes this owner's authority even when an error is
returned, so it is never retried. In contrast, stdin close retains and retries
the exact `IO.FS.Handle` after an error, because the native operation can fail
before it duplicates and closes the underlying descriptor.
-/
structure Hooks where
  closeRuntimeDirectory : Fd → IO (SysResult Unit) :=
    fun descriptor => ProcessGuard.Posix.close descriptor
  closeStdinHandle : IO.FS.Handle → IO (SysResult Unit) :=
    fun handle => closeWriteHandle handle

/-- Explicit grants for ambient child environment variables. Empty policy
inherits nothing. Each omission pair names a candidate variable and a reference
variable: an equal, nonempty reference value suppresses the inherited candidate.
Explicit environment entries are never suppressed by this policy. -/
structure EnvironmentPolicy where
  inheritNames : Array String := #[]
  inheritPrefixes : Array String := #[]
  omitInheritedValueMatches : Array (String × String) := #[]

structure Spec where
  childHost : System.FilePath
  command : Array String
  cwd : System.FilePath
  runtimeDirectory : System.FilePath
  stdoutLog : System.FilePath
  stderrLog : System.FilePath
  environment : Array (String × String) := #[]
  environmentPolicy : EnvironmentPolicy := {}
  startupTimeoutMs : Nat := defaultStartupTimeoutMs
  termTimeoutMs : Nat := defaultTermTimeoutMs
  killTimeoutMs : Nat := defaultKillTimeoutMs
  drainTimeoutMs : Nat := defaultDrainTimeoutMs
  /--
  Runs on the dedicated stdout pump after each chunk is persisted.  The action
  must remain finite: process-group absence guarantees pipe EOF, but cannot
  terminate arbitrary in-process callback IO.
  -/
  stdoutSink : Option Sink := none
  /-- Same finite-action contract as `stdoutSink`. -/
  stderrSink : Option Sink := none
  /--
  Called once after stdout reaches EOF; no unlogged bytes remain.  This action
  is part of pump drain and must also remain finite.
  -/
  stdoutEnd : Option (IO Unit) := none
  hooks : Hooks := {}

structure Launcher where
  client : Process.Guard.Client.Client
  containmentFailure : Guard.Registration.Error → IO Unit := fun _ => pure ()

structure Result where
  exitCode : UInt32
  stdoutBytes : Nat
  stderrBytes : Nat
deriving BEq, DecidableEq, Repr

private def containsNul (value : String) : Bool :=
  value.toUTF8.data.any (fun byte => byte == 0)

/-- Unicode whitespace and ASCII separator characters are not executable names. -/
private def isCommandWhitespace (character : Char) : Bool :=
  let value := character.toNat
  (value ≥ 0x09 && value ≤ 0x0d) ||
    (value ≥ 0x1c && value ≤ 0x20) ||
    value == 0x00a0 || value == 0x1680 ||
    (value ≥ 0x2000 && value ≤ 0x200a) ||
    value == 0x2028 || value == 0x2029 || value == 0x202f ||
    value == 0x205f || value == 0x3000

def isBlankArgv0 (value : String) : Bool :=
  value.toList.all isCommandWhitespace

def validateCommand (command : Array String) : Except Error Unit := do
  let some first := command[0]? | throw .commandRequired
  if isBlankArgv0 first then throw .blankArgv0
  for index in [0:command.size] do
    if containsNul command[index]! then throw (.commandContainsNul index)

private def validEnvironmentName (name : String) : Bool :=
  !name.isEmpty && !containsNul name && !name.toList.contains '='

def validateEnvironment (environment : Array (String × String)) : Except Error Unit := do
  for (name, value) in environment do
    if !validEnvironmentName name then throw (.invalidEnvironmentName name)
    if containsNul value then throw (.environmentContainsNul name)

private def lastEnvironmentValue?
    (environment : Array (String × String)) (name : String) : Option String :=
  environment.foldl
    (fun found pair => if pair.1 == name then some pair.2 else found) none

private def inheritedEnvironmentFrom
    (inherited : Array (String × String)) (policy : EnvironmentPolicy) :
    Array (String × String) :=
  inherited.filter fun (name, _) =>
    (policy.inheritNames.contains name ||
      policy.inheritPrefixes.any (fun namePrefix => name.startsWith namePrefix)) &&
    !(policy.omitInheritedValueMatches.any fun (candidate, reference) =>
      candidate == name && match lastEnvironmentValue? inherited reference with
        | none => false
        | some value => !value.isEmpty && lastEnvironmentValue? inherited name == some value)

/--
Build the exact replacement environment. Later explicit entries deliberately
remain later in the array because `IO.Process.spawn` applies entries from left
to right, so they override inherited values without restoring ambient state.
-/
def buildEnvironmentFrom
    (inherited explicit : Array (String × String)) (policy : EnvironmentPolicy := {}) :
    Except Error (Array (String × String)) := do
  validateEnvironment explicit
  let environment := inheritedEnvironmentFrom inherited policy ++ explicit
  validateEnvironment environment
  pure environment

private def spawnEnvironment
    (environment : Array (String × String)) : Array (String × Option String) :=
  environment.map fun (name, value) => (name, some value)

def childHostArguments
    (readyPath : System.FilePath) (startupTimeoutMs : Nat)
    (command : Array String) : Array String :=
  #["child-host", "--ready-file", readyPath.toString,
    "--startup-timeout-ms", toString startupTimeoutMs, "--"] ++ command

private def parseDecimalPid (bytes : ByteArray) : Option UInt32 :=
  if bytes.isEmpty then none else Id.run do
    let mut value : Option Nat := some 0
    for byte in bytes do
      match value with
      | none => pure ()
      | some current =>
          if byte < 48 || byte > 57 then
            value := none
          else
            let next := current * 10 + (byte - 48).toNat
            value := if next < UInt32.size then some next else none
    value.map UInt32.ofNat

/-- Strict ASCII parser for exactly `READY 1 <decimal-pid>\n`. -/
def parseReadyPayload (payload : ByteArray) (expectedPid : UInt32) : Except Error Unit := do
  if payload.size > maximumReadyBytes then
    throw (.malformedReady "ready payload exceeds 128 bytes")
  let header := "READY 1 ".toUTF8
  if payload.size ≤ header.size || payload.extract 0 header.size != header then
    throw (.malformedReady "ready payload has an invalid prefix")
  if payload[payload.size - 1]! != 10 then
    throw (.malformedReady "ready payload is not newline terminated")
  let digits := payload.extract header.size (payload.size - 1)
  let some observed := parseDecimalPid digits
    | throw (.malformedReady "ready PID is not an unsigned decimal integer")
  if observed != expectedPid then throw (.readyPidMismatch expectedPid observed)

private def timeout? (name : String) (milliseconds : Nat) : Except Error Timeout :=
  match Timeout.ofNat? milliseconds with
  | some timeout => .ok timeout
  | none => .error (.invalidTimeout name milliseconds)

private structure ValidatedSpec where
  childHost : System.FilePath
  command : Array String
  cwd : System.FilePath
  runtimeDirectory : System.FilePath
  stdoutLog : System.FilePath
  stderrLog : System.FilePath
  environment : Array (String × String)
  environmentPolicy : EnvironmentPolicy
  startupTimeoutMs : Nat
  termTimeout : Timeout
  killTimeout : Timeout
  drainTimeoutMs : Nat
  stdoutSink : Option Sink
  stderrSink : Option Sink
  stdoutEnd : Option (IO Unit)
  hooks : Hooks

private def absoluteNormalized (path : System.FilePath) : IO System.FilePath := do
  if path.isAbsolute then pure path.normalize
  else pure ((← IO.currentDir).join path).normalize

private def canonicalDirectory (name : String) (path : System.FilePath) : IO (Except Error System.FilePath) := do
  if containsNul path.toString then
    pure (.error (.invalidPath name path.toString "path contains NUL"))
  else if !(← path.isDir) then
    pure (.error (.invalidPath name path.toString "directory does not exist"))
  else
    try pure (.ok (← IO.FS.realPath path))
    catch error => pure (.error (.invalidPath name path.toString (toString error)))

private def noFollowDirectory
    (name : String) (path : System.FilePath) : IO (Except Error System.FilePath) := do
  if containsNul path.toString then
    pure (.error (.invalidPath name path.toString "path contains NUL"))
  else
    let absolute ← absoluteNormalized path
    try
      let metadata ← absolute.symlinkMetadata
      if metadata.type == .dir then pure (.ok absolute)
      else pure (.error (.invalidPath name path.toString "directory does not exist without following links"))
    catch error => pure (.error (.invalidPath name path.toString (toString error)))

private def canonicalOutput (name : String) (path : System.FilePath) : IO (Except Error System.FilePath) := do
  if containsNul path.toString then
    pure (.error (.invalidPath name path.toString "path contains NUL"))
  else
    let absolute ← absoluteNormalized path
    match absolute.parent, absolute.fileName with
    | some parent, some fileName =>
        if containsNul fileName || fileName.toUTF8.data.any (fun byte => byte == 47) then
          pure (.error (.invalidPath name path.toString "log name is not one flat component"))
        else
          match ← noFollowDirectory s!"{name} parent" parent with
          | .error error => pure (.error error)
          | .ok canonicalParent => pure (.ok (canonicalParent / fileName))
    | _, _ => pure (.error (.invalidPath name path.toString "log path has no file name"))

private def canonicalExecutable (path : System.FilePath) : IO (Except Error System.FilePath) := do
  if containsNul path.toString then
    pure (.error (.invalidPath "childHost" path.toString "path contains NUL"))
  else
    try
      let canonical ← IO.FS.realPath path
      let metadata ← canonical.metadata
      if metadata.type != .file then
        pure (.error (.executableUnavailable canonical.toString))
      else
        match ← isExecutablePath canonical.toString with
        | .error error => pure (.error (.fileSystem "validate child-host executable" error))
        | .ok false => pure (.error (.executableUnavailable canonical.toString))
        | .ok true => pure (.ok canonical)
    catch _ => pure (.error (.executableUnavailable path.toString))

private def validate (spec : Spec) : IO (Except Error ValidatedSpec) := do
  match validateCommand spec.command with
  | .error error => pure (.error error)
  | .ok () =>
      match validateEnvironment spec.environment with
      | .error error => pure (.error error)
      | .ok () =>
          match timeout? "startup" spec.startupTimeoutMs,
              timeout? "TERM" spec.termTimeoutMs,
              timeout? "KILL" spec.killTimeoutMs,
              timeout? "drain" spec.drainTimeoutMs with
          | .ok _, .ok termTimeout, .ok killTimeout, .ok _ =>
              match ← canonicalExecutable spec.childHost with
              | .error error => pure (.error error)
              | .ok childHost =>
                  match ← canonicalDirectory "cwd" spec.cwd with
                  | .error error => pure (.error error)
                  | .ok cwd =>
                      match ← noFollowDirectory "runtimeDirectory" spec.runtimeDirectory with
                      | .error error => pure (.error error)
                      | .ok runtimeDirectory =>
                          match ← canonicalOutput "stdoutLog" spec.stdoutLog with
                          | .error error => pure (.error error)
                          | .ok stdoutLog =>
                              match ← canonicalOutput "stderrLog" spec.stderrLog with
                              | .error error => pure (.error error)
                              | .ok stderrLog =>
                                  pure (.ok {
                                    childHost, command := spec.command, cwd,
                                    runtimeDirectory, stdoutLog, stderrLog,
                                    environment := spec.environment,
                                    environmentPolicy := spec.environmentPolicy,
                                    startupTimeoutMs := spec.startupTimeoutMs,
                                    termTimeout, killTimeout,
                                    drainTimeoutMs := spec.drainTimeoutMs,
                                    stdoutSink := spec.stdoutSink,
                                    stderrSink := spec.stderrSink,
                                    stdoutEnd := spec.stdoutEnd,
                                    hooks := spec.hooks
                                  })
          | .error error, _, _, _ | _, .error error, _, _ |
              _, _, .error error, _ | _, _, _, .error error => pure (.error error)

private def closeIgnoringError (descriptor : Fd) : IO Unit := do
  discard <| close descriptor

private def openSecureLog
    (label : String) (path : System.FilePath) : IO (Except Error Fd) := do
  let some parent := path.parent
    | pure (.error (.invalidPath label path.toString "log path has no parent"))
  let some name := path.fileName
    | pure (.error (.invalidPath label path.toString "log path has no name"))
  match ← openPrivateDirectory parent.toString with
  | .error error => pure (.error (.fileSystem s!"open {label} parent" error))
  | .ok directory =>
      let result : Except Error Fd ←
        match ← openPrivateOutputAt directory name with
        | .error error =>
            pure (Except.error (.fileSystem s!"create {label}" error))
        | .ok descriptor =>
            match ← fchmod600 descriptor with
            | .error error =>
                closeIgnoringError descriptor
                pure (Except.error (.fileSystem s!"chmod {label}" error))
            | .ok () =>
                match ← validatePrivateEmptyFile descriptor with
                | .error error =>
                    closeIgnoringError descriptor
                    pure (Except.error (.fileSystem s!"validate {label}" error))
                | .ok _ => pure (Except.ok descriptor)
      let directoryClosed ← close directory
      match result, directoryClosed with
      | .error error, _ => pure (.error error)
      | .ok descriptor, .ok () => pure (.ok descriptor)
      | .ok descriptor, .error error =>
          closeIgnoringError descriptor
          pure (.error (.fileSystem s!"close {label} parent" error))

private structure OpenLogs where
  stdout : Fd
  stderr : Fd

private def openLogs (spec : ValidatedSpec) : IO (Except Error OpenLogs) := do
  match ← openSecureLog "stdout log" spec.stdoutLog with
  | .error error => pure (.error error)
  | .ok stdout =>
      match ← openSecureLog "stderr log" spec.stderrLog with
      | .ok stderr => pure (.ok { stdout, stderr })
      | .error error =>
          closeIgnoringError stdout
          pure (.error error)

private def hexDigit (value : Nat) : Char :=
  if value < 10 then Char.ofNat ('0'.toNat + value)
  else Char.ofNat ('a'.toNat + value - 10)

private def hexBytes (bytes : ByteArray) : String :=
  String.join <| bytes.toList.map fun byte =>
    String.singleton (hexDigit (byte.toNat / 16)) ++
      String.singleton (hexDigit (byte.toNat % 16))

private def freshReadyName : IO (Except Error String) := do
  match ← secureRandomBytes 16 with
  | .error error => pure (.error (.fileSystem "generate ready-file name" error))
  | .ok bytes => pure (.ok s!".child-host-{hexBytes bytes}.ready")

private partial def readReadyBytes
    (descriptor : Fd) (accumulator : ByteArray := ByteArray.empty) :
    IO (Except Error ByteArray) := do
  if accumulator.size > maximumReadyBytes then
    pure (.error (.malformedReady "ready payload exceeds 128 bytes"))
  else
    match ← read descriptor (UInt32.ofNat (maximumReadyBytes + 1 - accumulator.size)) with
    | .error error =>
        if error == Errno.interrupted then readReadyBytes descriptor accumulator
        else pure (.error (.fileSystem "read ready file" error))
    | .ok bytes =>
        if bytes.isEmpty then pure (.ok accumulator)
        else readReadyBytes descriptor (accumulator ++ bytes)

private def readReady
    (runtimeDirectory : Fd) (name : String) (expectedPid : UInt32) :
    IO (Except Error Bool) := do
  match ← openPrivateInputAt runtimeDirectory name (UInt64.ofNat maximumReadyBytes) with
  | .error error =>
      if error == Errno.notFound then pure (.ok false)
      else pure (.error (.fileSystem "open ready file" error))
  | .ok (descriptor, _) =>
      let bytes ← readReadyBytes descriptor
      let closed ← close descriptor
      match bytes, closed with
      | .error error, _ => pure (.error error)
      | .ok _, .error error => pure (.error (.fileSystem "close ready file" error))
      | .ok payload, .ok () =>
          match parseReadyPayload payload expectedPid with
          | .error error => pure (.error error)
          | .ok () => pure (.ok true)

private partial def removeReadyAs
    (runtimeDirectory : Fd) (name action : String) :
    IO (Except Error Unit) := do
  match ← unlinkAt runtimeDirectory name with
  | .ok () => pure (.ok ())
  | .error error =>
      if error == Errno.interrupted then
        removeReadyAs runtimeDirectory name action
      else if error == Errno.notFound then pure (.ok ())
      else pure (.error (.fileSystem action error))

private def removeReady
    (runtimeDirectory : Fd) (name : String) : IO (Except Error Unit) :=
  removeReadyAs runtimeDirectory name "remove ready file"

private abbrev PipedConfig : IO.Process.StdioConfig := {
  stdin := .piped, stdout := .piped, stderr := .piped
}

private abbrev ClosedStdinConfig : IO.Process.StdioConfig := {
  stdin := .null, stdout := .piped, stderr := .piped
}

private inductive ActiveChild where
  | piped (child : IO.Process.Child PipedConfig)
  /--
  `takeStdin` transferred the pipe handle out of the child, but the immediate
  half-close did not report success.  Retaining both values makes the close
  retryable without restoring write access or losing child-wait custody.
  -/
  | stdinClosePending
      (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
  | stdinClosed (child : IO.Process.Child ClosedStdinConfig)

namespace ActiveChild

private def kill : ActiveChild → IO Unit
  | .piped child => child.kill
  | .stdinClosePending child _ => child.kill
  | .stdinClosed child => child.kill

private def wait : ActiveChild → IO UInt32
  | .piped child => child.wait
  | .stdinClosePending child _ => child.wait
  | .stdinClosed child => child.wait

private def tryWait : ActiveChild → IO (Option UInt32)
  | .piped child => child.tryWait
  | .stdinClosePending child _ => child.tryWait
  | .stdinClosed child => child.tryWait

end ActiveChild

private inductive TerminationTarget where
  | local (child : IO.Process.Child PipedConfig)
  | guarded (registration : Registration)
  | inactive

private def containTarget (target : Std.Mutex TerminationTarget) : IO Unit := do
  target.atomically do
    let current ← get
    set TerminationTarget.inactive
    match current with
    | .local child => try child.kill catch _ => pure ()
    | .guarded registration => discard <| registration.terminate
    | .inactive => pure ()

private partial def pumpLoop
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit))
    (count : Nat := 0) : IO (Except Error Nat) := do
  match ← handleReadSome source (UInt32.ofNat pumpChunkBytes) with
  | .error error =>
      if error == Errno.interrupted then
        pumpLoop stream source log sink endAction count
      else
        pure (.error (.pump stream s!"read failed: {strerror error}"))
  | .ok bytes =>
      if bytes.isEmpty then
        match endAction with
        | none => pure (.ok count)
        | some action =>
            try
              action
              pure (.ok count)
            catch error =>
              pure (.error (.pump stream s!"end callback failed: {error}"))
      else
        match ← writeAll log bytes with
        | .error error => pure (.error (.pump stream s!"log write failed: {strerror error}"))
        | .ok () =>
            match sink with
            | none => pumpLoop stream source log sink endAction (count + bytes.size)
            | some deliver =>
                try
                  deliver bytes
                  pumpLoop stream source log sink endAction (count + bytes.size)
                catch error =>
                  pure (.error (.pump stream s!"sink failed after log write: {error}"))

private def finishPumpLog (stream : OutputStream) (log : Fd) : IO (Except Error Unit) := do
  let synced ← fsync log
  let closed ← close log
  match synced, closed with
  | .error error, _ => pure (.error (.pump stream s!"log fsync failed: {strerror error}"))
  | .ok (), .error error => pure (.error (.pump stream s!"log close failed: {strerror error}"))
  | .ok (), .ok () => pure (.ok ())

private def runPump
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit))
    (target : Std.Mutex TerminationTarget) :
    IO (Except Error Nat) := do
  let body ← pumpLoop stream source log sink endAction
  let finished ← finishPumpLog stream log
  let result : Except Error Nat := match body, finished with
    | .error error, _ => .error error
    | .ok _, .error error => .error error
    | .ok count, .ok () => .ok count
  match result with
  | .error _ => try containTarget target catch _ => pure ()
  | .ok _ => pure ()
  pure result

private abbrev PumpTask := Task (Except IO.Error (Except Error Nat))

private def startPump
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit))
    (target : Std.Mutex TerminationTarget) :
    BaseIO PumpTask :=
  IO.asTask (runPump stream source log sink endAction target) Task.Priority.dedicated

private def finishedPumpError (task : PumpTask) : IO (Option Error) := do
  if !(← IO.hasFinished task) then pure none
  else
    match ← IO.wait task with
    | .error error => pure (some (.process "pump task" (toString error)))
    | .ok (.error error) => pure (some error)
    | .ok (.ok _) => pure none

private partial def awaitReadyUntil
    (child : IO.Process.Child PipedConfig) (runtimeDirectory : Fd)
    (readyName : String) (stdoutPump stderrPump : PumpTask)
    (deadlineNanos : Nat) (timeoutMs : Nat) : IO (Except Error Unit) := do
  match ← finishedPumpError stdoutPump with
  | some error => pure (.error error)
  | none =>
      match ← finishedPumpError stderrPump with
      | some error => pure (.error error)
      | none =>
          match ← child.tryWait with
          | some exitCode => pure (.error (.childExitedBeforeReady exitCode))
          | none =>
              match ← readReady runtimeDirectory readyName child.pid with
              | .error error => pure (.error error)
              | .ok true => pure (.ok ())
              | .ok false =>
                  let now ← IO.monoNanosNow
                  if now ≥ deadlineNanos then pure (.error (.startupTimedOut timeoutMs))
                  else
                    IO.sleep (UInt32.ofNat readyPollIntervalMs)
                    awaitReadyUntil child runtimeDirectory readyName stdoutPump stderrPump
                      deadlineNanos timeoutMs

private def awaitReady
    (child : IO.Process.Child PipedConfig) (runtimeDirectory : Fd)
    (readyName : String) (stdoutPump stderrPump : PumpTask)
    (timeoutMs : Nat) : IO (Except Error Unit) := do
  let started ← IO.monoNanosNow
  awaitReadyUntil child runtimeDirectory readyName stdoutPump stderrPump
    (started + timeoutMs * 1_000_000) timeoutMs

private def waitPump (task : PumpTask) : IO (Except Error Nat) := do
  match ← IO.wait task with
  | .error error => pure (.error (.process "wait for pump" (toString error)))
  | .ok result => pure result

private partial def awaitPumpTasksUntil
    (stdoutPump stderrPump : PumpTask) (deadlineNanos : Nat)
    (timeoutMs : Nat) : IO (Except Error (Nat × Nat)) := do
  if (← IO.hasFinished stdoutPump) && (← IO.hasFinished stderrPump) then
    match ← waitPump stdoutPump, ← waitPump stderrPump with
    | .ok stdoutBytes, .ok stderrBytes => pure (.ok (stdoutBytes, stderrBytes))
    | .error error, _ | _, .error error => pure (.error error)
  else
    let now ← IO.monoNanosNow
    if now ≥ deadlineNanos then pure (.error (.pumpDrainTimedOut timeoutMs))
    else
      IO.sleep 1
      awaitPumpTasksUntil stdoutPump stderrPump deadlineNanos timeoutMs

private def awaitPumpTasks
    (stdoutPump stderrPump : PumpTask) (timeoutMs : Nat) :
    IO (Except Error (Nat × Nat)) := do
  let started ← IO.monoNanosNow
  awaitPumpTasksUntil stdoutPump stderrPump
    (started + timeoutMs * 1_000_000) timeoutMs

private def advanceState
    (state : Std.Mutex State) (command : Model.Managed.Command) :
    IO (Except Error Unit) :=
  state.atomically do
    let current ← get
    let transition := Model.Managed.step current command
    if transition.decision == .advanced then
      set transition.state
      pure (.ok ())
    else
      pure (.error (.invariantViolation current.phase command))

private def markUncertain (state : Std.Mutex State) : IO Unit := do
  state.atomically do
    let current ← get
    set (Model.Managed.step current .uncertainty).state

private def fromRegistrar (result : Except Guard.Registration.Error Unit) : Except Error Unit :=
  result.mapError Error.registrar

private def definitiveRegisterRejection
    (processGroup : ProcessGroupId) : Guard.Registration.Error → Bool
  | .guard .register (.rejected (.register rejected) _) => rejected == processGroup
  | _ => false

private inductive RuntimeDirectoryState where
  /-- The exact directory descriptor remains callable authority. -/
  | owned
  /--
  The close operation has been selected.  This state is published before the
  syscall because an error return may still have consumed the Linux fd number.
  -/
  | releaseInProgress
  /-- The one allowed close attempt completed; its stable result is replayed. -/
  | released (result : Except Error Unit)

private structure RuntimeDirectoryOwner where
  descriptor : Fd
  readyName : String
  closeDescriptor : Fd → IO (SysResult Unit)
  state : Std.Mutex RuntimeDirectoryState

namespace RuntimeDirectoryOwner

private def removeReadyNameSafe
    (owner : RuntimeDirectoryOwner) (name action : String) :
    IO (Except Error Unit) := do
  try removeReadyAs owner.descriptor name action
  catch error =>
    pure (.error (.process action (toString error)))

private def removeReadySafe
    (owner : RuntimeDirectoryOwner) : IO (Except Error Unit) := do
  let ready ← owner.removeReadyNameSafe owner.readyName "remove ready file"
  let temporary ← owner.removeReadyNameSafe
    (ProcessGuard.readyTemporaryName owner.readyName) "remove ready temporary"
  pure <| match ready, temporary with
    | .error error, _ => .error error
    | .ok (), result => result

private def closeSafe
    (owner : RuntimeDirectoryOwner) : IO (Except Error Unit) := do
  try
    match ← owner.closeDescriptor owner.descriptor with
    | .ok () => pure (.ok ())
    | .error error =>
        pure (.error (.fileSystem "close runtime directory" error))
  catch error =>
    pure (.error (.process "close runtime directory" (toString error)))

/--
Remove both names owned by this launch and consume the runtime-directory
descriptor.  The deterministic temporary name bounds crash cleanup without
scanning or touching another launch's entries.  Both unlink attempts and the
close run even after an earlier failure, and the descriptor is never retried
after ownership transfer.  Later callers receive the exact cached outcome
instead of acting on a potentially reused fd number.
-/
private def release (owner : RuntimeDirectoryOwner) : IO (Except Error Unit) :=
  owner.state.atomically do
    match ← get with
    | .released result => pure result
    | .releaseInProgress =>
        pure (.error (.process "close runtime directory"
          "runtime-directory release was interrupted after ownership transfer"))
    | .owned =>
        let removed ← owner.removeReadySafe
        set RuntimeDirectoryState.releaseInProgress
        let closed ← owner.closeSafe
        let result := match removed, closed with
          | .error error, _ => Except.error error
          | .ok (), result => result
        set (RuntimeDirectoryState.released result)
        pure result

private def isReleased (owner : RuntimeDirectoryOwner) : IO Bool :=
  owner.state.atomically do
    match ← get with
    | .owned => pure false
    | .releaseInProgress | .released _ => pure true

end RuntimeDirectoryOwner

private inductive RetainedLaunchCustody where
  | local
  /--
  `REGISTER` has been issued but no definitive acknowledgement or rejection
  has yet been observed. The retained registrar and process-group identity are
  the remaining cleanup authority.
  -/
  | registering (registrar : Registrar) (processGroup : ProcessGroupId)
  | tentative (registration : TentativeRegistration)
  | guarded (registration : Registration)

private structure RetainedLaunchResources where
  child : Std.Mutex (Option ActiveChild)
  rootExitObserved : Std.Mutex Bool
  closeStdinHandle : IO.FS.Handle → IO (SysResult Unit)
  target : Std.Mutex TerminationTarget
  stdoutLog : Fd
  stderrLog : Fd
  stdoutPump : IO.Ref (Option PumpTask)
  stderrPump : IO.Ref (Option PumpTask)
  runtimeDirectory : RuntimeDirectoryOwner
  custody : IO.Ref RetainedLaunchCustody
  supervisor : Std.Mutex State
  drainTimeoutMs : Nat
  containmentTask : Std.Mutex (Option (Task (Except IO.Error Unit)))

/--
Concrete authority retained after a post-spawn launch failure. Its constructor
and resources are private: callers can keep the capability alive, but cannot
reuse raw descriptors or manufacture cleanup proof from a diagnostic string.
-/
structure LaunchCleanupOwner where
  private mk ::
  private resources : RetainedLaunchResources

inductive LaunchError where
  /-- Validation/open/spawn failed before any child ownership existed. -/
  | definitive (error : Error)
  /-- A child or guard operation may remain; the exact authority is retained. -/
  | retained (error : Error) (owner : LaunchCleanupOwner)

namespace LaunchError

def error : LaunchError → Error
  | .definitive error | .retained error _ => error

def render (failure : LaunchError) : String :=
  reprStr failure.error

instance : ToString LaunchError where
  toString := render

instance : Repr LaunchError where
  reprPrec failure _ := repr failure.error

end LaunchError

private def RetainedLaunchResources.killRootBestEffort
    (resources : RetainedLaunchResources) : IO Unit := do
  match ← resources.child.atomically get with
  | none => pure ()
  | some child =>
      try child.kill catch _ => pure ()

private def RetainedLaunchResources.ensureRootExit
    (resources : RetainedLaunchResources) : IO (Except Error Unit) :=
  resources.rootExitObserved.atomically do
    if ← get then
      pure (.ok ())
    else
      match ← resources.child.atomically get with
      | none =>
          pure (.error (.process "wait for retained launch child"
            "child ownership was released before root exit was observed"))
      | some child =>
          try
            discard <| child.wait
            set true
            pure (.ok ())
          catch error =>
            pure (.error (.process "wait for retained launch child"
              (toString error)))

private def RetainedLaunchResources.releaseExitedChildHandles
    (resources : RetainedLaunchResources) : IO (Except Error Unit) :=
  resources.child.atomically do
    match ← get with
    | none => pure (.ok ())
    | some (.stdinClosed _) =>
        set (none : Option ActiveChild)
        pure (.ok ())
    | some (.stdinClosePending _ stdin) =>
        try
          match ← resources.closeStdinHandle stdin with
          | .ok () =>
              set (none : Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close retained launch child stdin"
                (strerror error)))
        catch error =>
          pure (.error (.process "close retained launch child stdin"
            (toString error)))
    | some (.piped child) =>
        try
          let (stdin, childWithoutStdin) ← child.takeStdin
          -- Publish the exact retry authority before attempting the native
          -- close. A syscall failure must not be converted into GC ownership.
          set (some (ActiveChild.stdinClosePending childWithoutStdin stdin) :
            Option ActiveChild)
          match ← resources.closeStdinHandle stdin with
          | .ok () =>
              set (none : Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close retained launch child stdin"
                (strerror error)))
        catch error =>
          pure (.error (.process "close retained launch child stdin"
            (toString error)))

private def RetainedLaunchResources.settleChild
    (resources : RetainedLaunchResources) : IO (Except Error Unit) := do
  match ← resources.ensureRootExit with
  | .error error => pure (.error error)
  | .ok () => resources.releaseExitedChildHandles

private def RetainedLaunchResources.containBestEffort
    (resources : RetainedLaunchResources) : IO Unit := do
  match ← resources.custody.get with
  | .local => pure ()
  | .guarded registration =>
      discard <| registration.terminate
      discard <| registration.close
  | .tentative registration =>
      -- ABORT can only close a tentative pidfd; it can never signal it.
      discard <| registration.abort
  | .registering _ _ =>
      -- No token was acknowledged.  The guard treats any possibly-created
      -- entry as tentative and closes it without signaling when this failed
      -- control channel is contained.
      pure ()
  resources.killRootBestEffort
  resources.target.atomically do set TerminationTarget.inactive
  discard <| resources.settleChild
  match ← resources.stdoutPump.get, ← resources.stderrPump.get with
  | some stdoutPump, some stderrPump =>
      discard <| awaitPumpTasks stdoutPump stderrPump resources.drainTimeoutMs
  | some stdoutPump, none =>
      discard <| waitPump stdoutPump
      closeIgnoringError resources.stderrLog
  | none, some stderrPump =>
      closeIgnoringError resources.stdoutLog
      discard <| waitPump stderrPump
  | none, none =>
      closeIgnoringError resources.stdoutLog
      closeIgnoringError resources.stderrLog
  discard <| resources.runtimeDirectory.release

private def LaunchCleanupOwner.startContainment
    (owner : LaunchCleanupOwner) : BaseIO Unit := do
  owner.resources.containmentTask.atomically do
    match ← get with
    | some _ => pure ()
    | none =>
        let task ←
          IO.asTask owner.resources.containBestEffort Task.Priority.dedicated
        set (some task)

namespace LaunchCleanupOwner

private def settleRegistration
    (owner : LaunchCleanupOwner) : IO (Except Error Unit) := do
  match ← owner.resources.custody.get with
  | .local => pure (.ok ())
  | .guarded registration =>
      let custody ← registration.snapshot
      match custody.phase with
      | .closed => pure (.ok ())
      | .registered =>
          match fromRegistrar (← registration.terminate) with
          | .error error => pure (.error error)
          | .ok () => pure (fromRegistrar (← registration.close))
      | .tentative =>
          pure (.error (.process "settle guard registration"
            "confirmed registration regressed to tentative custody"))
  | .tentative registration =>
      match fromRegistrar (← registration.abort) with
      | .ok () =>
          owner.resources.custody.set .local
          pure (.ok ())
      | .error error => pure (.error error)
  | .registering _ processGroup =>
      pure (.error (Error.process "settle ambiguous guard registration"
        (s!"REGISTER for process group {processGroup} returned no token; " ++
        "generation containment must close its tentative guard custody")))

private def settlePumps
    (owner : LaunchCleanupOwner) : IO (Except Error Unit) := do
  match ← owner.resources.stdoutPump.get, ← owner.resources.stderrPump.get with
  | some stdoutPump, some stderrPump =>
      pure ((← awaitPumpTasks stdoutPump stderrPump
        owner.resources.drainTimeoutMs).map fun _ => ())
  | some _, none | none, some _ | none, none =>
      -- Partial construction provides no proof-bearing pump completion result.
      -- Retain the cleanup owner because safe settlement cannot be established.
      pure (.error (.process "settle retained launch pumps"
        "the launch failed before both proof-bearing pump tasks were published"))

/--
Join and settle the concrete authority returned by a post-spawn launch
failure. The original background containment task is joined first; subsequent
calls then retry only still-owned guard operations and cached/retry-safe pump
or runtime-directory operations. Success proves that no child/guard/log/runtime
capability remains live.
-/
def close (owner : LaunchCleanupOwner) : IO (Except Error Unit) := do
  owner.startContainment
  let task? ← owner.resources.containmentTask.atomically get
  let some task := task?
    | pure (.error (.process "join retained launch cleanup"
        "containment owner was not published"))
  match ← IO.wait task with
  | .error error =>
      pure (.error (.process "join retained launch cleanup" (toString error)))
  | .ok () =>
      let registration ← owner.settleRegistration
      let child ← owner.resources.settleChild
      let pumps ← owner.settlePumps
      let runtime ← owner.resources.runtimeDirectory.release
      owner.resources.target.atomically do
        set TerminationTarget.inactive
      pure <| match registration, child, pumps, runtime with
        | .error error, _, _, _ | _, .error error, _, _
        | _, _, .error error, _ | _, _, _, .error error =>
            .error error
        | .ok (), .ok (), .ok (), .ok () => .ok ()

end LaunchCleanupOwner

private inductive OperationState where
  /-- A child wait handle still exists. -/
  | live
  /--
  The root exit code has been retained after consuming the wait observation.
  Cleanup may be resumed without a second wait or a forged exit observation;
  a failed stdin half-close may still retain its exact Handle separately.
  -/
  | exited (exitCode : UInt32) (retainedFailure : Option Error)
  /-- A permanent cleanup outcome is stable and replayable. -/
  | terminal (result : Except Error Result)

structure Handle where
  private mk ::
  private child : Std.Mutex (Option ActiveChild)
  private registration : Registration
  private stdoutPump : PumpTask
  private stderrPump : PumpTask
  private runtimeDirectory : RuntimeDirectoryOwner
  private closeStdinHandle : IO.FS.Handle → IO (SysResult Unit)
  private drainTimeoutMs : Nat
  private supervisor : Std.Mutex State
  private operation : Std.Mutex OperationState

namespace Handle

def snapshot (handle : Handle) : IO State :=
  handle.supervisor.atomically get

private def child? (handle : Handle) : IO (Option ActiveChild) :=
  handle.child.atomically get

/-- Write raw bytes to the managed command's still-piped stdin. -/
def writeStdin (handle : Handle) (bytes : ByteArray) (flush : Bool := true) :
    IO (Except Error Unit) :=
  handle.child.atomically do
    match ← get with
    | none => pure (.error (.process "write stdin" "managed process is already complete"))
    | some (.stdinClosePending _ _) =>
        pure (.error (.process "write stdin" "managed process stdin close is pending"))
    | some (.stdinClosed _) =>
        pure (.error (.process "write stdin" "managed process stdin is closed"))
    | some (.piped child) =>
        try
          child.stdin.write bytes
          if flush then child.stdin.flush
          pure (.ok ())
        catch error => pure (.error (.process "write stdin" (toString error)))

/--
Half-close the managed command's stdin while retaining stdout/stderr and child
custody.  Repeated closes are idempotent; later writes are rejected.
-/
def closeStdin (handle : Handle) : IO (Except Error Unit) := do
  handle.child.atomically do
    match ← get with
    | none =>
        pure (.error (.process "close stdin" "managed process is already complete"))
    | some (.stdinClosed _) => pure (.ok ())
    | some (.stdinClosePending child stdin) =>
        try
          match ← handle.closeStdinHandle stdin with
          | .ok () =>
              set (some (ActiveChild.stdinClosed child) : Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close stdin" (strerror error)))
        catch error => pure (.error (.process "close stdin" (toString error)))
    | some (.piped child) =>
        try
          let (stdin, childWithoutStdin) ← child.takeStdin
          -- Publish retained ownership before attempting the native half-close:
          -- failure may precede `dup2`, in which case only this handle can retry.
          set (some (ActiveChild.stdinClosePending childWithoutStdin stdin) :
            Option ActiveChild)
          match ← handle.closeStdinHandle stdin with
          | .ok () =>
              set (some (ActiveChild.stdinClosed childWithoutStdin) :
                Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close stdin" (strerror error)))
        catch error => pure (.error (.process "close stdin" (toString error)))

/--
Discharge post-wait child-handle ownership explicitly.  In particular, a
caller need not have half-closed stdin before natural exit.  A failed native
half-close retains the exact Handle in `stdinClosePending`, because failure may
have preceded `dup2`; it is never replaced by a bare, retry-unsafe fd number.
-/
private def releaseExitedChildHandles (handle : Handle) : IO (Except Error Unit) :=
  handle.child.atomically do
    match ← get with
    | none => pure (.ok ())
    | some (.stdinClosed _) =>
        set (none : Option ActiveChild)
        pure (.ok ())
    | some (.stdinClosePending _ stdin) =>
        try
          match ← handle.closeStdinHandle stdin with
          | .ok () =>
              set (none : Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close exited child stdin" (strerror error)))
        catch error =>
          pure (.error (.process "close exited child stdin" (toString error)))
    | some (.piped child) =>
        try
          let (stdin, childWithoutStdin) ← child.takeStdin
          set (some (ActiveChild.stdinClosePending childWithoutStdin stdin) :
            Option ActiveChild)
          match ← handle.closeStdinHandle stdin with
          | .ok () =>
              set (none : Option ActiveChild)
              pure (.ok ())
          | .error error =>
              pure (.error (.process "close exited child stdin" (strerror error)))
        catch error =>
          pure (.error (.process "close exited child stdin" (toString error)))

private def ensureRootExitObserved (handle : Handle) : IO (Except Error Unit) := do
  let state ← handle.snapshot
  match state.phase with
  | .released => advanceState handle.supervisor .rootExitObserved
  | .rootExited | .groupAbsent | .registrationClosed | .closed => pure (.ok ())
  | phase => pure (.error (.invariantViolation phase .rootExitObserved))

private def ensureGroupAbsence (handle : Handle) : IO (Except Error Unit) := do
  let state ← handle.snapshot
  match state.phase with
  | .rootExited =>
      match fromRegistrar (← handle.registration.cleanupAfterRootExit) with
      | .error error => pure (.error error)
      | .ok () =>
          advanceState handle.supervisor
            .groupAbsenceAndCustodyReleaseAcknowledged
  | .groupAbsent | .registrationClosed | .closed => pure (.ok ())
  | phase => pure (.error (.invariantViolation phase
      .groupAbsenceAndCustodyReleaseAcknowledged))

private def ensureRegistrationClosed
    (handle : Handle) : IO (Except Error Unit) := do
  let state ← handle.snapshot
  match state.phase with
  | .groupAbsent =>
      match fromRegistrar (← handle.registration.close) with
      | .error error => pure (.error error)
      | .ok () =>
          advanceState handle.supervisor .registrationCloseAcknowledged
  | .registrationClosed | .closed => pure (.ok ())
  | phase => pure (.error (.invariantViolation phase
      .registrationCloseAcknowledged))

private def finishCustodyAndPumps
    (handle : Handle) : IO (Except Error (Nat × Nat)) := do
  match ← handle.ensureRootExitObserved with
  | .error error => pure (.error error)
  | .ok () =>
      match ← handle.ensureGroupAbsence with
      | .error error => pure (.error error)
      | .ok () =>
          match ← handle.ensureRegistrationClosed with
          | .error error => pure (.error error)
          | .ok () =>
              awaitPumpTasks handle.stdoutPump handle.stderrPump
                handle.drainTimeoutMs

private inductive FinishOutcome where
  /-- Pump tasks still own their descriptors; retain the exit code and retry. -/
  | retry (error : Error) (retainedFailure : Option Error)
  /-- All safe cleanup is exhausted and this exact outcome is stable. -/
  | terminal (result : Except Error Result)

private def permanentFinishFailure
    (handle : Handle) (error : Error) : IO FinishOutcome := do
  markUncertain handle.supervisor
  pure (.terminal (.error error))

/--
Resume the proof-bearing post-exit sequence.  Runtime-directory release runs on
every body outcome and is itself one-shot, so a pump/registrar failure cannot
strand that descriptor.  Drain timeout and a retained stdin Handle are
retryable: no ambiguous success is accepted, and the retained exit code allows
a later call to resume without a second child-wait observation.  If an earlier
custody/runtime failure is permanent, it is retained while stdin ownership is
discharged and becomes the eventual stable terminal result.
-/
private def finishAfterExit
    (handle : Handle) (exitCode : UInt32)
    (retainedFailure : Option Error) : IO FinishOutcome := do
  let body : Except Error (Nat × Nat) ←
    match retainedFailure with
    | some error => pure (.error error)
    | none =>
        try handle.finishCustodyAndPumps
        catch error =>
          pure (.error (.process "finish managed process" (toString error)))
  let runtimeReleased ← handle.runtimeDirectory.release
  let childReleased ← handle.releaseExitedChildHandles
  let bodyFailure := match body with
    | .error error => if error.cleanupRetryable then none else some error
    | .ok _ => none
  let runtimeFailure := match runtimeReleased with
    | .error error => some error
    | .ok () => none
  let permanentFailure :=
    (retainedFailure.orElse fun _ => bodyFailure).orElse fun _ =>
      runtimeFailure
  match childReleased with
  | .error childError =>
      match permanentFailure with
      | some error =>
          markUncertain handle.supervisor
          pure (.retry error (some error))
      | none =>
          let reported := match body with
            | .error error => error
            | .ok _ => childError
          pure (.retry reported none)
  | .ok () =>
    match permanentFailure with
    | some error => handle.permanentFinishFailure error
    | none =>
      match body, runtimeReleased with
      | .error error, .ok () => pure (.retry error none)
      | .error error, .error _ => handle.permanentFinishFailure error
      | .ok _, .error error => handle.permanentFinishFailure error
      | .ok (stdoutBytes, stderrBytes), .ok () =>
          let state ← handle.snapshot
          let advanced ←
            if state.phase == .closed then pure (.ok ())
            else advanceState handle.supervisor .pumpsDrained
          match advanced with
          | .error error => handle.permanentFinishFailure error
          | .ok () =>
              pure (.terminal (.ok { exitCode, stdoutBytes, stderrBytes }))

private def replayTerminal
    (action : String) (result : Except Error Result) : Except Error Result :=
  match result with
  | .error error => .error error
  | .ok _ => .error (.process action "managed process was already completed")

/--
Poll and retain the direct child's exit exactly once.  This callback is total
and nonblocking so the guarded registrar can invoke it immediately before each
atomic `RELEASE` liveness probe without weakening its bounded termination proof.
-/
private def observeRootExit
    (children : Std.Mutex (Option ActiveChild))
    (observation : IO.Ref (Option (Except IO.Error UInt32))) : IO Unit := do
  if (← observation.get).isSome then pure ()
  else
    -- A blocked stdin writer may own `children`.  Guard signaling must never
    -- wait behind that pipe write, so each registrar probe only attempts this
    -- mutex and retries on the next bounded poll if it is busy.
    let attempted ← children.tryAtomically do
      match ← get with
      | none => pure (Except.ok none)
      | some child =>
          try pure (Except.ok (← child.tryWait))
          catch error => pure (Except.error error)
    match attempted with
    | none => pure ()
    | some (.error error) => observation.set (some (.error error))
    | some (.ok none) => pure ()
    | some (.ok (some exitCode)) => observation.set (some (.ok exitCode))

/--
Await natural exit, then KILL descendants, prove absence, unregister, and
drain both pumps.  `pumpDrainTimedOut` retains the observed exit and remains
retryable on this same handle; a caller must not release external admission
until a later call succeeds or a permanent error is contained.
-/
def await (handle : Handle) : IO (Except Error Result) :=
  handle.operation.atomically do
    match ← get with
    | .terminal result => pure (replayTerminal "await" result)
    | .exited exitCode retainedFailure =>
        match ← handle.finishAfterExit exitCode retainedFailure with
        | .retry error retained =>
            set (OperationState.exited exitCode retained)
            pure (.error error)
        | .terminal result =>
            set (OperationState.terminal result)
            pure result
    | .live =>
      match ← handle.child? with
      | none => pure (.error (.process "await" "child handles were already released"))
      | some child =>
          let exitResult : Except IO.Error UInt32 ←
            try pure (Except.ok (← child.wait))
            catch error => pure (Except.error error)
          match exitResult with
          | .error error =>
              markUncertain handle.supervisor
              pure (.error (.process "wait for child" (toString error)))
          | .ok exitCode =>
              set (OperationState.exited exitCode none)
              match ← handle.finishAfterExit exitCode none with
              | .retry error retained =>
                  set (OperationState.exited exitCode retained)
                  pure (.error error)
              | .terminal result =>
                  set (OperationState.terminal result)
                  pure result

/--
Observe natural exit without blocking.  A positive observation consumes the
child handles and runs the same custody/absence/pump proof path as `await`.
After `pumpDrainTimedOut`, later calls resume from the retained exit code.
-/
def tryAwait (handle : Handle) : IO (Except Error (Option Result)) :=
  handle.operation.atomically do
    match ← get with
    | .terminal result =>
        pure ((replayTerminal "try await" result).map some)
    | .exited exitCode retainedFailure =>
        match ← handle.finishAfterExit exitCode retainedFailure with
        | .retry error retained =>
            set (OperationState.exited exitCode retained)
            pure (.error error)
        | .terminal result =>
            set (OperationState.terminal result)
            pure (result.map some)
    | .live =>
      match ← handle.child? with
      | none => pure (.error (.process "try await" "child handles were already released"))
      | some child =>
          let exitResult : Except IO.Error (Option UInt32) ←
            try pure (Except.ok (← child.tryWait))
            catch error => pure (Except.error error)
          match exitResult with
          | .error error =>
              markUncertain handle.supervisor
              pure (.error (.process "poll child" (toString error)))
          | .ok none => pure (.ok none)
          | .ok (some exitCode) =>
              set (OperationState.exited exitCode none)
              match ← handle.finishAfterExit exitCode none with
              | .retry error retained =>
                  set (OperationState.exited exitCode retained)
                  pure (.error error)
              | .terminal result =>
                  set (OperationState.terminal result)
                  pure (result.map some)

/-- TERM/KILL a live child under guard custody, then run the same proven cleanup path. -/
def terminate (handle : Handle) : IO (Except Error Result) :=
  handle.operation.atomically do
    match ← get with
    | .terminal result => pure (replayTerminal "terminate" result)
    | .exited exitCode retainedFailure =>
        match ← handle.finishAfterExit exitCode retainedFailure with
        | .retry error retained =>
            set (OperationState.exited exitCode retained)
            pure (.error error)
        | .terminal result =>
            set (OperationState.terminal result)
            pure result
    | .live =>
      let rootExit ← IO.mkRef (none : Option (Except IO.Error UInt32))
      let stopped := fromRegistrar (←
        handle.registration.terminateObservingRoot
          (observeRootExit handle.child rootExit))
      let observed ← rootExit.get
      match stopped with
      | .error error =>
          -- The registrar can fail after the observer has consumed wait.
          -- Retain that exact exit code so a later cleanup retry never
          -- performs a second wait or loses root-exit evidence.
          let observationFailed := match observed with
            | some (.error _) => true
            | some (.ok _) | none => false
          match observed with
          | some (.ok exitCode) =>
              set (OperationState.exited exitCode none)
          | some (.error _) | none => pure ()
          -- A failed wait probe can itself have consumed native state; it
          -- remains ambiguous even when the guard's bounded liveness result
          -- would otherwise be safe to retry.
          if observationFailed || !error.cleanupRetryable then
            markUncertain handle.supervisor
          pure (.error error)
      | .ok () =>
          let exitResult : Except Error UInt32 ←
            match observed with
            | some (.ok exitCode) => pure (.ok exitCode)
            | some (.error error) =>
                pure (.error
                  (.process "poll terminated child" (toString error)))
            | none =>
                match ← handle.child? with
                | none => pure (.error
                    (.process "terminate" "child handles were already released"))
                | some child =>
                    let waited : Except IO.Error UInt32 ←
                      try pure (Except.ok (← child.wait))
                      catch error => pure (Except.error error)
                    pure (waited.mapError fun error =>
                      .process "wait for terminated child" (toString error))
          match exitResult with
          | .error error =>
              markUncertain handle.supervisor
              pure (.error error)
          | .ok exitCode =>
              set (OperationState.exited exitCode none)
              -- `finishAfterExit` sees already-empty custody and still performs
              -- the proof-bearing close/drain sequence.
              match ← handle.finishAfterExit exitCode none with
              | .retry error retained =>
                  set (OperationState.exited exitCode retained)
                  pure (.error error)
              | .terminal result =>
                  set (OperationState.terminal result)
                  pure result

end Handle

private def completePostSpawnLaunch
    (launcher : Launcher) (spec : ValidatedSpec)
    (child : IO.Process.Child PipedConfig) (readyName : String)
    (owner : LaunchCleanupOwner) (stdoutPump stderrPump : PumpTask) :
    IO (Except Error Handle) := do
  let supervisor := owner.resources.supervisor
  let target := owner.resources.target
  let runtimeOwner := owner.resources.runtimeDirectory
  match ← advanceState supervisor .childSpawned with
  | .error error =>
      markUncertain supervisor
      pure (.error error)
  | .ok () =>
      match ← awaitReady child runtimeOwner.descriptor readyName stdoutPump stderrPump
          spec.startupTimeoutMs with
      | .error error =>
          match error with
          | .childExitedBeforeReady _ =>
              -- `tryWait` consumed the root-exit observation. Persist that
              -- proof before handing the child to retained cleanup.
              owner.resources.rootExitObserved.atomically do set true
          | _ => pure ()
          markUncertain supervisor
          pure (.error error)
      | .ok () =>
          match ← advanceState supervisor .readyPidMatched with
          | .error error =>
              markUncertain supervisor
              pure (.error error)
          | .ok () =>
              let some processGroup := ProcessGroupId.ofNat? child.pid.toNat
                | pure (.error
                    (.process "register child-host" "spawn returned PID zero"))
              let registrar : Registrar := {
                client := launcher.client
                settings := {
                  termTimeout := spec.termTimeout
                  killTimeout := spec.killTimeout
                }
                containmentFailure := launcher.containmentFailure
              }
              -- Publish ambiguous REGISTER authority before issuing the
              -- request, so an exception cannot strand an unrepresented
              -- registration attempt.
              owner.resources.custody.set
                (.registering registrar processGroup)
              match ← registrar.prepare processGroup with
              | .error error =>
                  if definitiveRegisterRejection processGroup error then
                    owner.resources.custody.set .local
                  else
                    markUncertain supervisor
                  pure (.error (.registrar error))
              | .ok tentative =>
                  owner.resources.custody.set (.tentative tentative)
                  -- The unreaped child handle pins this PID against reuse.
                  -- Revalidate group leadership after REGISTER bound its
                  -- pidfd and before CONFIRM permits any guard signal.
                  let identityValid ← match ← getpgid child.pid with
                    | .ok actual => pure (actual == child.pid)
                    | .error _ => pure false
                  if !identityValid then
                    match fromRegistrar (← tentative.abort) with
                    | .ok () =>
                        owner.resources.custody.set .local
                        pure (.error (.process "confirm child-host registration"
                          "child ceased to be its process-group leader after REGISTER"))
                    | .error error =>
                        markUncertain supervisor
                        pure (.error error)
                  else
                    match ← tentative.confirm with
                    | .error error =>
                        markUncertain supervisor
                        pure (.error (.registrar error))
                    | .ok registration =>
                        owner.resources.custody.set (.guarded registration)
                        target.atomically do
                          set (TerminationTarget.guarded registration)
                        match ← advanceState supervisor .registerAcknowledged with
                        | .error error =>
                            markUncertain supervisor
                            pure (.error error)
                        | .ok () =>
                            let gateResult : Except IO.Error Unit ←
                              try
                                child.stdin.write
                                  (ByteArray.empty.push childHostGateByte)
                                child.stdin.flush
                                pure (Except.ok ())
                              catch error => pure (Except.error error)
                            match gateResult with
                            | .error error =>
                                markUncertain supervisor
                                pure (.error
                                  (.process "release child-host gate" (toString error)))
                            | .ok () =>
                                match ← advanceState supervisor .gateWriteAcknowledged with
                                | .error error =>
                                    markUncertain supervisor
                                    pure (.error error)
                                | .ok () =>
                                    match ← removeReady runtimeOwner.descriptor readyName with
                                    | .error error =>
                                        markUncertain supervisor
                                        pure (.error error)
                                    | .ok () =>
                                        pure (.ok (.mk
                                          owner.resources.child registration
                                          stdoutPump stderrPump runtimeOwner
                                          spec.hooks.closeStdinHandle
                                          spec.drainTimeoutMs supervisor
                                          (← Std.Mutex.new OperationState.live)))

/--
Launch a real child-host, authenticate readiness, acquire guard custody, and
only then write and flush byte `0x01`. No managed handle exists before the
gate-release proof transition succeeds.
-/
private def launchValidatedCore
    (launcher : Launcher) (spec : ValidatedSpec)
    (retainedOwner : IO.Ref (Option LaunchCleanupOwner)) :
    IO (Except LaunchError Handle) := do
  match ← openPrivateDirectory spec.runtimeDirectory.toString with
  | .error error =>
      pure (.error (.definitive
        (.fileSystem "open runtime directory" error)))
  | .ok runtimeDirectory =>
      match ← openLogs spec with
      | .error error =>
          closeIgnoringError runtimeDirectory
          pure (.error (.definitive error))
      | .ok logs =>
          match ← freshReadyName with
          | .error error =>
              closeIgnoringError logs.stdout
              closeIgnoringError logs.stderr
              closeIgnoringError runtimeDirectory
              pure (.error (.definitive error))
          | .ok readyName =>
              let readyPath := spec.runtimeDirectory / readyName
              let inheritedResult : Except IO.Error (Array (String × String)) ←
                try pure (Except.ok (← Std.Internal.UV.System.osEnviron))
                catch error => pure (Except.error error)
              match inheritedResult with
              | .error error =>
                  closeIgnoringError logs.stdout
                  closeIgnoringError logs.stderr
                  closeIgnoringError runtimeDirectory
                  pure (.error (.definitive
                    (.process "read environment" (toString error))))
              | .ok inherited =>
                  let environment :=
                    inheritedEnvironmentFrom inherited spec.environmentPolicy ++ spec.environment
                  let spawnArgs : IO.Process.SpawnArgs := {
                    cmd := spec.childHost.toString
                    args := childHostArguments readyPath spec.startupTimeoutMs spec.command
                    cwd := some spec.cwd
                    env := spawnEnvironment environment
                    inheritEnv := false
                    stdin := .piped
                    stdout := .piped
                    stderr := .piped
                  }
                  -- All support authority is allocated while no child exists.
                  -- Therefore `.ok child` can assemble its retained owner
                  -- purely before the first fallible post-spawn action.
                  let supervisor ← Std.Mutex.new State.prepared
                  let target ← Std.Mutex.new TerminationTarget.inactive
                  let runtimeState ←
                    Std.Mutex.new RuntimeDirectoryState.owned
                  let stdoutPumpRef ← IO.mkRef none
                  let stderrPumpRef ← IO.mkRef none
                  let custody ← IO.mkRef RetainedLaunchCustody.local
                  let containmentTask ← Std.Mutex.new none
                  let childOwner ←
                    Std.Mutex.new (none : Option ActiveChild)
                  let rootExitObserved ← Std.Mutex.new false
                  let spawnResult : Except IO.Error (IO.Process.Child PipedConfig) ←
                    try pure (Except.ok (← IO.Process.spawn spawnArgs))
                    catch error => pure (Except.error error)
                  match spawnResult with
                  | .error error =>
                      closeIgnoringError logs.stdout
                      closeIgnoringError logs.stderr
                      closeIgnoringError runtimeDirectory
                      pure (.error (.definitive
                        (.process "spawn child-host" (toString error))))
                  | .ok child =>
                      childOwner.atomically do
                        set (some (ActiveChild.piped child) :
                          Option ActiveChild)
                      let runtimeOwner : RuntimeDirectoryOwner := {
                        descriptor := runtimeDirectory
                        readyName
                        closeDescriptor := spec.hooks.closeRuntimeDirectory
                        state := runtimeState
                      }
                      let owner : LaunchCleanupOwner := .mk {
                        child := childOwner
                        rootExitObserved
                        closeStdinHandle := spec.hooks.closeStdinHandle
                        target
                        stdoutLog := logs.stdout
                        stderrLog := logs.stderr
                        stdoutPump := stdoutPumpRef
                        stderrPump := stderrPumpRef
                        runtimeDirectory := runtimeOwner
                        custody
                        supervisor
                        drainTimeoutMs := spec.drainTimeoutMs
                        containmentTask
                      }
                      retainedOwner.set (some owner)
                      let completed : Except Error Handle ←
                        try
                          target.atomically do
                            set (TerminationTarget.local child)
                          let stdoutPump ←
                            startPump .stdout child.stdout logs.stdout
                              spec.stdoutSink spec.stdoutEnd target
                          stdoutPumpRef.set (some stdoutPump)
                          let stderrPump ←
                            startPump .stderr child.stderr logs.stderr
                              spec.stderrSink none target
                          stderrPumpRef.set (some stderrPump)
                          completePostSpawnLaunch launcher spec child readyName
                            owner stdoutPump stderrPump
                        catch exception =>
                          markUncertain supervisor
                          pure (.error
                            (.process "complete child-host launch"
                              (toString exception)))
                      match completed with
                      | .ok handle => pure (.ok handle)
                      | .error error =>
                          owner.startContainment
                          pure (.error (.retained error owner))

private def launchValidated
    (launcher : Launcher) (spec : ValidatedSpec) :
    IO (Except LaunchError Handle) := do
  let retainedOwner ← IO.mkRef none
  try
    launchValidatedCore launcher spec retainedOwner
  catch exception =>
    let error :=
      Error.process "complete child-host launch" (toString exception)
    match ← retainedOwner.get with
    | none => pure (.error (.definitive error))
    | some owner =>
        markUncertain owner.resources.supervisor
        owner.startContainment
        pure (.error (.retained error owner))

def Launcher.launch
    (launcher : Launcher) (spec : Spec) :
    IO (Except LaunchError Handle) := do
  let validated : Except LaunchError ValidatedSpec ←
    try
      match ← validate spec with
      | .error error =>
          pure (Except.error (LaunchError.definitive error))
      | .ok validated => pure (Except.ok validated)
    catch exception =>
      pure (Except.error (LaunchError.definitive
        (.process "prepare child-host launch" (toString exception))))
  match validated with
  | Except.error error => pure (Except.error error)
  | Except.ok validated => launchValidated launcher validated

end Process.Managed
