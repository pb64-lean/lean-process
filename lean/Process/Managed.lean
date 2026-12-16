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
retried by higher-level exactly-once wrappers. A retryable cleanup error
takes precedence while a permanent diagnostic is retained for settlement.
-/
def cleanupRetryable : Error → Bool
  | .registrar (.remainedAlive _) => true
  | .pumpDrainTimedOut _ => true
  | .process "await" "cleanup is pending" => true
  | .process "close stdin" "managed process is already complete" => false
  | .process "close stdin" _ | .process "close exited child stdin" _
  | .process "close retained launch child stdin" _ => true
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

/-- Accepted readiness is bounded, newline-terminated, and names the exact child PID. -/
def ExactReadyPayload (payload : ByteArray) (pid : UInt32) : Prop :=
  payload.size ≤ maximumReadyBytes ∧
    "READY 1 ".toUTF8.size < payload.size ∧
    payload.extract 0 "READY 1 ".toUTF8.size = "READY 1 ".toUTF8 ∧
    payload[payload.size - 1]! = 10 ∧
    parseDecimalPid (payload.extract "READY 1 ".toUTF8.size (payload.size - 1)) = some pid

theorem parseReadyPayload_exact (payload : ByteArray) (pid : UInt32)
    (accepted : parseReadyPayload payload pid = .ok ()) : ExactReadyPayload payload pid := by
  unfold parseReadyPayload at accepted
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at accepted
  split at accepted
  · contradiction
  · rename_i bounded
    split at accepted
    · contradiction
    · rename_i header
      split at accepted
      · contradiction
      · rename_i newline
        split at accepted
        · rename_i observed parsed
          split at accepted
          · contradiction
          · rename_i same
            have same : observed = pid := by simpa using same
            subst observed
            have headerFields : "READY 1 ".toUTF8.size < payload.size ∧
                (payload.extract 0 "READY 1 ".toUTF8.size != "READY 1 ".toUTF8) = false := by
              simpa using header
            have headerEqual : payload.extract 0 "READY 1 ".toUTF8.size = "READY 1 ".toUTF8 := by
              apply ByteArray.ext
              apply eq_of_beq
              have equal := headerFields.2
              change (!( (payload.extract 0 "READY 1 ".toUTF8.size).data ==
                "READY 1 ".toUTF8.data)) = false at equal
              simpa using equal
            exact ⟨Nat.le_of_not_gt bounded,
              headerFields.1, headerEqual,
              by simpa using newline, parsed⟩
        · contradiction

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
  stdinLock : Std.Mutex Unit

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

private def validate (launcher : Launcher) (spec : Spec) : IO (Except Error ValidatedSpec) := do
  if (← launcher.client.snapshot).phase == .terminal then
    return .error (.process "validate guard client" (toString Guard.Client.Error.closed))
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
                                    stdinLock := ← Std.Mutex.new ()
                                  })
          | .error error, _, _, _ | _, .error error, _, _ |
              _, _, .error error, _ | _, _, _, .error error => pure (.error error)

private def closeIgnoringError (descriptor : Fd) : IO Unit := do
  discard <| close descriptor

private def createSecureLog (label : String) (directory : Fd) (name : String) : IO (Except Error Fd) := do
  match ← openPrivateOutputAt directory name with
  | .error error => pure (.error (.fileSystem s!"create {label}" error))
  | .ok descriptor =>
      match ← fchmod600 descriptor with
      | .error error =>
          closeIgnoringError descriptor
          pure (.error (.fileSystem s!"chmod {label}" error))
      | .ok () =>
          match ← validatePrivateEmptyFile descriptor with
          | .error error =>
              closeIgnoringError descriptor
              pure (.error (.fileSystem s!"validate {label}" error))
          | .ok _ => pure (.ok descriptor)

private def openSecureLog
    (label : String) (path : System.FilePath) : IO (Except Error Fd) := do
  let some parent := path.parent
    | pure (.error (.invalidPath label path.toString "log path has no parent"))
  let some name := path.fileName
    | pure (.error (.invalidPath label path.toString "log path has no name"))
  match ← openPrivateDirectory parent.toString with
  | .error error => pure (.error (.fileSystem s!"open {label} parent" error))
  | .ok directory =>
      let result ← createSecureLog label directory name
      let directoryClosed ← close directory
      match result, directoryClosed with
      | .error error, _ => pure (.error error)
      | .ok descriptor, .ok () => pure (.ok descriptor)
      | .ok descriptor, .error error =>
          closeIgnoringError descriptor
          pure (.error (.fileSystem s!"close {label} parent" error))

def LogEffects.Opened (semantics : Process.Effect.MonadSemantics IO world)
    (label : String) (path : System.FilePath) (before : world) (descriptor : Fd) (after : world) : Prop :=
  semantics.execute (openSecureLog label path) before (.ok descriptor) after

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

def ReadyNameEffects.Generated (semantics : Process.Effect.MonadSemantics IO world)
    (before : world) (name : String) (after : world) : Prop :=
  semantics.execute freshReadyName before (.ok name) after

namespace ReadyEffects

open Process.Effect

inductive ReadOperation : Type → Type where
  | read (descriptor : Fd) (maximum : UInt32) : ReadOperation (SysResult ByteArray)

def invokeRead : {α : Type} → ReadOperation α → IO α
  | _, .read descriptor maximum => Posix.read descriptor maximum

/-- One bounded read; EINTR retains the exact descriptor and accumulated bytes. -/
def readStep (descriptor : Fd) (accumulator : ByteArray) :
    Program ReadOperation (Sum (Except Error ByteArray) ByteArray) :=
  if accumulator.size > maximumReadyBytes then
    .done (.inl (.error (.malformedReady "ready payload exceeds 128 bytes")))
  else
    .call (.read descriptor (UInt32.ofNat (maximumReadyBytes + 1 - accumulator.size)))
      fun result => .done <| match result with
        | .error error =>
            if error == Errno.interrupted then .inr accumulator
            else .inl (.error (.fileSystem "read ready file" error))
        | .ok bytes =>
            if bytes.isEmpty then .inl (.ok accumulator)
            else .inr (accumulator ++ bytes)

def readMachine (descriptor : Fd) :
    Machine ReadOperation ByteArray (Except Error ByteArray) :=
  ⟨readStep descriptor⟩

/-- Byte provenance: only returned chunks are appended; only EOF returns a payload. -/
inductive Reads (descriptor : Fd) : ByteArray →
    List (Event ReadOperation) → ByteArray → Prop where
  | eof (bounded : accumulator.size ≤ maximumReadyBytes)
      (empty : bytes.isEmpty = true) :
      Reads descriptor accumulator
        [⟨_, .read descriptor (UInt32.ofNat (maximumReadyBytes + 1 - accumulator.size)),
          .ok bytes⟩] accumulator
  | interrupted (bounded : accumulator.size ≤ maximumReadyBytes) :
      Reads descriptor accumulator tail payload →
      Reads descriptor accumulator
        (⟨_, .read descriptor (UInt32.ofNat (maximumReadyBytes + 1 - accumulator.size)),
          .error Errno.interrupted⟩ :: tail) payload
  | chunk (bounded : accumulator.size ≤ maximumReadyBytes)
      (nonempty : bytes.isEmpty = false) :
      Reads descriptor (accumulator ++ bytes) tail payload →
      Reads descriptor accumulator
        (⟨_, .read descriptor (UInt32.ofNat (maximumReadyBytes + 1 - accumulator.size)),
          .ok bytes⟩ :: tail) payload

private theorem readStep_done
    (descriptor : Fd) (accumulator payload : ByteArray) (trace : List (Event ReadOperation))
    (execution : Executes (readStep descriptor accumulator) trace (.inl (.ok payload))) :
    Reads descriptor accumulator trace payload := by
  unfold readStep at execution
  split at execution
  · cases execution
  · rename_i bounded
    have bounded : accumulator.size ≤ maximumReadyBytes := Nat.le_of_not_gt bounded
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
        · rename_i empty
          cases execution
          exact .eof bounded empty
        · cases execution

private theorem readStep_next
    (descriptor : Fd) (accumulator next payload : ByteArray)
    (first rest : List (Event ReadOperation))
    (execution : Executes (readStep descriptor accumulator) first (.inr next))
    (continuation : Reads descriptor next rest payload) :
    Reads descriptor accumulator (first ++ rest) payload := by
  unfold readStep at execution
  split at execution
  · cases execution
  · rename_i bounded
    have bounded : accumulator.size ≤ maximumReadyBytes := Nat.le_of_not_gt bounded
    cases execution with
    | call execution =>
      rename_i tail result
      cases result with
      | error error =>
        dsimp only at execution
        split at execution
        · rename_i interrupted
          have equal : error = Errno.interrupted := eq_of_beq interrupted
          subst error
          cases execution
          exact .interrupted bounded continuation
        · cases execution
      | ok bytes =>
        dsimp only at execution
        split at execution
        · cases execution
        · rename_i nonempty
          cases execution
          exact .chunk bounded (Bool.eq_false_iff.mpr nonempty) continuation

theorem read_success_provenance
    (descriptor : Fd) (accumulator payload : ByteArray) (trace : List (Event ReadOperation))
    (execution : (readMachine descriptor).Executes accumulator trace (.ok payload)) :
    Reads descriptor accumulator trace payload := by
  generalize returned : Except.ok payload = result at execution
  induction execution with
  | done execution =>
    rw [← returned] at execution
    exact readStep_done _ _ _ _ execution
  | next execution _ ih =>
    exact readStep_next _ _ _ _ _ _ execution (ih returned)

def readChecked (descriptor : Fd) :
    IO {result : Except Error ByteArray //
      ∃ trace, (readMachine descriptor).Executes ByteArray.empty trace result} :=
  (readMachine descriptor).interpret invokeRead ByteArray.empty

inductive Operation : Type → Type where
  | open (directory : Fd) (name : String) :
      Operation {result : SysResult (Fd × UInt64) //
        ∃ trace, Executes (Posix.PrivateInputEffects.program directory name
          (UInt64.ofNat maximumReadyBytes)) trace result}
  | read (descriptor : Fd) :
      Operation {result : Except Error ByteArray //
        ∃ trace, (readMachine descriptor).Executes ByteArray.empty trace result}
  | close (descriptor : Fd) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .open directory name =>
      Posix.PrivateInputEffects.openChecked directory name (UInt64.ofNat maximumReadyBytes)
  | _, .read descriptor => readChecked descriptor
  | _, .close descriptor => Posix.close descriptor

def program (runtimeDirectory : Fd) (name : String) (expectedPid : UInt32) :
    Program Operation (Except Error Bool) :=
  .call (.open runtimeDirectory name) fun opened =>
    match opened.val with
    | .error error =>
        if error == Errno.notFound then .done (.ok false)
        else .done (.error (.fileSystem "open ready file" error))
    | .ok (descriptor, _) =>
        .call (.read descriptor) fun bytes =>
          .call (.close descriptor) fun closed =>
            .done <| match bytes.val, closed with
              | .error error, _ => .error error
              | .ok _, .error error => .error (.fileSystem "close ready file" error)
              | .ok payload, .ok () =>
                  match parseReadyPayload payload expectedPid with
                  | .error error => .error error
                  | .ok () => .ok true

/-- Positive readiness composes the checked opener and reader, and closes before returning. -/
theorem success_authenticated
    (directory : Fd) (name : String) (pid : UInt32) (trace : List (Event Operation))
    (execution : Executes (program directory name pid) trace (.ok true)) :
    ∃ descriptor size payload,
      (∃ opened, Executes (Posix.PrivateInputEffects.program directory name
        (UInt64.ofNat maximumReadyBytes)) opened (.ok (descriptor, size))) ∧
      (∃ reads, (readMachine descriptor).Executes ByteArray.empty reads (.ok payload)) ∧
      parseReadyPayload payload pid = .ok () ∧
      ∃ preceding, trace = preceding ++ [⟨_, .close descriptor, .ok ()⟩] := by
  unfold program at execution
  cases execution with
  | call execution =>
    rename_i tail opened
    rcases opened with ⟨opened, openCertificate⟩
    cases opened with
    | error error =>
      dsimp only at execution
      split at execution <;> cases execution
    | ok pair =>
      rcases pair with ⟨descriptor, size⟩
      cases execution with
      | call execution =>
        rename_i tail bytes
        rcases bytes with ⟨bytes, readCertificate⟩
        cases execution with
        | call execution =>
          rename_i tail closed
          cases bytes with
          | error error => cases execution
          | ok payload =>
            cases closed with
            | error error => cases execution
            | ok value =>
              cases value
              dsimp only at execution
              split at execution
              · cases execution
              · rename_i parsed
                cases execution
                exact ⟨descriptor, size, payload, openCertificate, readCertificate,
                  parsed, [
                    ⟨_, .open directory name, ⟨.ok (descriptor, size), openCertificate⟩⟩,
                    ⟨_, .read descriptor, ⟨.ok payload, readCertificate⟩⟩], rfl⟩

def checked (directory : Fd) (name : String) (pid : UInt32) :
    IO {result : Except Error Bool // ∃ trace, Executes (program directory name pid) trace result} :=
  (program directory name pid).interpret invoke

/-- Erased readiness capability produced only by a positive certified execution. -/
abbrev Accepted (directory : Fd) (name : String) (pid : UInt32) :=
  { _value : Unit // ∃ trace, Executes (program directory name pid) trace (.ok true) }

end ReadyEffects

private def readReady
    (runtimeDirectory : Fd) (name : String) (expectedPid : UInt32) :
    IO {result : Except Error Bool // ∃ trace,
      Process.Effect.Executes (ReadyEffects.program runtimeDirectory name expectedPid) trace result} :=
  ReadyEffects.checked runtimeDirectory name expectedPid

namespace UnlinkEffects

open Process.Effect

inductive Operation : Type → Type where
  | unlink (directory : Fd) (name : String) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .unlink directory name => unlinkAt directory name

def step (directory : Fd) (name action : String) (_ : Unit) :
    Program Operation (Sum (Except Error Unit) Unit) :=
  .call (.unlink directory name) fun result =>
    .done <| match result with
      | .ok () => .inl (.ok ())
      | .error error =>
          if error == Errno.interrupted then .inr ()
          else if error == Errno.notFound then .inl (.ok ())
          else .inl (.error (.fileSystem action error))

def machine (directory : Fd) (name action : String) : Machine Operation Unit (Except Error Unit) :=
  ⟨step directory name action⟩

/-- Every successful retry loop ends with unlink success or an exact ENOENT observation. -/
theorem success_observes_absence (directory : Fd) (name action : String)
    (trace : List (Event Operation))
    (execution : (machine directory name action).Executes () trace (.ok ())) :
    ∃ preceding result,
      (result = .ok () ∨ result = .error Errno.notFound) ∧
      trace = preceding ++ [⟨_, .unlink directory name, result⟩] := by
  generalize initialEq : () = initial at execution
  generalize resultEq : Except.ok () = result at execution
  induction execution with
  | done executed =>
      cases executed with
      | call executed =>
          rename_i rest returned
          cases returned with
          | ok value =>
              cases value
              cases executed
              exact ⟨[], .ok (), Or.inl rfl, rfl⟩
          | error error =>
              dsimp only at executed
              split at executed
              · cases executed
              · split at executed
                · rename_i notInterrupted absent
                  cases executed
                  have same : error = Errno.notFound := by simpa using absent
                  exact ⟨[], .error error, Or.inr (congrArg Except.error same), rfl⟩
                · cases executed; cases resultEq
  | next executed remaining ih =>
      obtain ⟨preceding, result, absent, exactTrace⟩ := ih (by cases ‹Unit›; rfl) resultEq
      exact ⟨_, result, absent, by rw [exactTrace, List.append_assoc]⟩

def checked
    (runtimeDirectory : Fd) (name action : String) : IO (Except Error Unit) := do
  pure (← (machine runtimeDirectory name action).interpret invoke ()).val

end UnlinkEffects

private def removeReadyAs := UnlinkEffects.checked

private def removeReady
    (runtimeDirectory : Fd) (name : String) : IO (Except Error Unit) :=
  removeReadyAs runtimeDirectory name "remove ready file"

abbrev PipedConfig : IO.Process.StdioConfig := {
  stdin := .piped, stdout := .piped, stderr := .piped
}

abbrev ClosedStdinConfig : IO.Process.StdioConfig := {
  stdin := .null, stdout := .piped, stderr := .piped
}

namespace StdinEffects

open Process.Effect

inductive Operation : Type → Type where
  | take (child : IO.Process.Child PipedConfig) :
      Operation (Except IO.Error (IO.FS.Handle × IO.Process.Child ClosedStdinConfig))
  | close (stdin : IO.FS.Handle) : Operation (SysResult Unit)

def takeProgram (child : IO.Process.Child PipedConfig) :
    Program Operation (Except IO.Error (IO.FS.Handle × IO.Process.Child ClosedStdinConfig)) :=
  .call (.take child) .done

def closeProgram (stdin : IO.FS.Handle) : Program Operation (SysResult Unit) :=
  .call (.close stdin) .done

def Transferred (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle) : Prop :=
  ∃ original trace, Executes (takeProgram original) trace (.ok (stdin, child))

abbrev Receipt (pid : UInt32) :=
  { _value : Unit // ∃ (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle),
    child.pid = pid ∧ Transferred child stdin ∧
      ∃ trace, Executes (closeProgram stdin) trace (.ok ()) }

def invoke (closeHandle : IO.FS.Handle → IO (SysResult Unit)) :
    {α : Type} → Operation α → IO α
  | _, .take child => do
      try pure (.ok (← child.takeStdin)) catch error => pure (.error error)
  | _, .close stdin => closeHandle stdin

def takeChecked (child : IO.Process.Child PipedConfig) :
    IO (Except IO.Error {pair : IO.FS.Handle × IO.Process.Child ClosedStdinConfig //
      Transferred pair.2 pair.1}) := do
  let result ← (takeProgram child).interpret (invoke closeWriteHandle)
  match returned : result.val with
  | .error error => pure (.error error)
  | .ok pair => pure (.ok ⟨pair, by
      obtain ⟨trace, execution⟩ := result.property
      exact ⟨child, trace, by simpa only [returned] using execution⟩⟩)

def closeChecked (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : Transferred child stdin) : IO (SysResult (Receipt child.pid)) := do
  let result ← (closeProgram stdin).interpret (invoke closeHandle)
  match returned : result.val with
  | .error error => pure (.error error)
  | .ok () => pure (.ok ⟨(), by
      refine ⟨child, stdin, rfl, transferred, ?_⟩
      simpa only [returned] using result.property⟩)

/-- Closure witnesses retain the exact transferred Handle, never a reusable fd number. -/
theorem receipt_exact (pid : UInt32) (receipt : Receipt pid) :
    ∃ (original : IO.Process.Child PipedConfig)
      (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
      (transferTrace closeTrace : List (Event Operation)),
      child.pid = pid ∧
      Executes (takeProgram original) transferTrace (.ok (stdin, child)) ∧
      Executes (closeProgram stdin) closeTrace (.ok ()) := by
  obtain ⟨child, stdin, same, ⟨original, transferTrace, transfer⟩, closeTrace, closed⟩ := receipt.property
  exact ⟨original, child, stdin, transferTrace, closeTrace, same, transfer, closed⟩

end StdinEffects

inductive StdinEffects.ChildState where
  | piped (child : IO.Process.Child PipedConfig)
  /--
  `takeStdin` transferred the pipe handle out of the child, but the immediate
  half-close did not report success.  Retaining both values makes the close
  retryable without restoring write access or losing child-wait custody.
  -/
  | stdinClosePending
      (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
      (transferred : StdinEffects.Transferred child stdin)
  | stdinClosed (child : IO.Process.Child ClosedStdinConfig)
      (receipt : StdinEffects.Receipt child.pid)

private abbrev ActiveChild := StdinEffects.ChildState

namespace ActiveChild

private def pid : ActiveChild → UInt32
  | .piped child => child.pid
  | .stdinClosePending child _ _ => child.pid
  | .stdinClosed child _ => child.pid

end ActiveChild

namespace RootEffects

open Process.Effect

inductive Operation : Type → Type where
  | wait {config : IO.Process.StdioConfig} (child : IO.Process.Child config) :
      Operation (Except IO.Error UInt32)
  | poll {config : IO.Process.StdioConfig} (child : IO.Process.Child config) :
      Operation (Except IO.Error (Option UInt32))
  | kill (pid : UInt32) : Operation (SysResult Unit)

/-- One poll never blocks or spins. EINTR and nonterminal notifications
leave an empty cache and the same observer can try again. -/
def pollResult : SysResult (Option WaitStatus) → Except IO.Error (Option UInt32)
  | .ok status => .ok (status.map waitStatusExitCode)
  | .error error =>
      match waitFailure (error == Errno.interrupted) with
      | .waitInterrupted => .ok none
      | _ => .error (.otherError error (strerror error))

theorem interrupted_wait_retries (state : State) :
    pollResult (.error Errno.interrupted) = .ok none ∧
    step state (waitFailure (Errno.interrupted == Errno.interrupted)) = ⟨state, .retryWait⟩ := by
  simp only [pollResult, beq_self_eq_true]
  exact ⟨rfl, rfl⟩

/-- Only a terminal status can return a code. Keep the exclusive wait right
through interruptions and traced stops without touching the supervisor. -/
private def waitForExit (pid : Pid) : IO (Except IO.Error UInt32) := do
  repeat
    match pollResult (← waitPidOnce pid true) with
    | .error error => return .error error
    | .ok none => continue
    | .ok (some code) => return .ok code

def invoke : {α : Type} → Operation α → IO α
  | _, .wait child => do
      try waitForExit child.pid catch error => pure (.error error)
  | _, .poll child => do
      try pure (pollResult (← waitPidNoHang child.pid)) catch error => pure (.error error)
  | _, .kill pid => signalProcess pid .kill

def waitProgram (child : IO.Process.Child config) : Program Operation (Except IO.Error UInt32) :=
  .call (.wait child) .done

def pollProgram (child : IO.Process.Child config) : Program Operation (Except IO.Error (Option UInt32)) :=
  .call (.poll child) .done

/-- The native Child is present only in erased evidence, never retained by a completed result. -/
structure Observation where
  pid : UInt32
  exitCode : UInt32
  reaped : ∃ (config : IO.Process.StdioConfig) (child : IO.Process.Child config), child.pid = pid ∧
    ((∃ trace, Executes (waitProgram child) trace (.ok exitCode)) ∨
      (∃ trace, Executes (pollProgram child) trace (.ok (some exitCode))))
  deriving DecidableEq

def waitChecked (child : IO.Process.Child config) : IO (Except IO.Error Observation) := do
  let result ← (waitProgram child).interpret invoke
  match returned : result.val with
  | .error error => pure (.error error)
  | .ok exitCode => pure (.ok ⟨child.pid, exitCode, by
      refine ⟨config, child, rfl, Or.inl ?_⟩
      simpa only [returned] using result.property⟩)

def pollChecked (child : IO.Process.Child config) : IO (Except IO.Error (Option Observation)) := do
  let result ← (pollProgram child).interpret invoke
  match returned : result.val with
  | .error error => pure (.error error)
  | .ok none => pure (.ok none)
  | .ok (some exitCode) => pure (.ok (some ⟨child.pid, exitCode, by
      refine ⟨config, child, rfl, Or.inr ?_⟩
      simpa only [returned] using result.property⟩))

def permitsRelease : Option (Except IO.Error Observation) → Bool
  | some (.ok _) => true
  | some (.error _) | none => false

/-- The managed registrar's release permission requires a retained reaping receipt. -/
theorem permitsRelease_reaped (cached : Option (Except IO.Error Observation))
    (permitted : permitsRelease cached = true) :
    ∃ observation, cached = some (.ok observation) := by
  cases cached with
  | none => cases permitted
  | some result =>
    cases result with
    | error error => cases permitted
    | ok observation => exact ⟨observation, rfl⟩

/-- Called while holding the root-observation mutex, before any PID can be reused. -/
def signalLocal (cached : Option Observation) (pid : UInt32) : Program Operation Unit :=
  match cached with
  | some _ => .done ()
  | none => .call (.kill pid) fun _ => .done ()

theorem local_signal_requires_no_reap_receipt (cached : Option Observation) (pid actual : UInt32)
    (trace : List (Event Operation))
    (invocation : Invokes (signalLocal cached pid) trace (.kill actual)) :
    cached = none ∧ actual = pid ∧ trace = [] := by
  cases cached with
  | some observation => cases invocation
  | none =>
      cases invocation with
      | here => exact ⟨rfl, rfl, rfl⟩
      | step remaining => cases remaining

def signalLocalChecked (cached : Option Observation) (pid : UInt32) : IO Unit := do
  discard <| (signalLocal cached pid).interpret invoke

/-- A successful wait observation is published before another cleanup caller can enter. -/
def waitCached (sample : IO (Except error Observation)) :
    Std.AtomicT (Option Observation) IO (Except error Observation) := do
  match ← get with
  | some observation => pure (.ok observation)
  | none =>
      match ← sample with
      | .error error => pure (.error error)
      | .ok observation =>
          set (some observation)
          pure (.ok observation)

def pollCached (sample : IO (Except error (Option Observation))) :
    Std.AtomicT (Option Observation) IO (Except error (Option Observation)) := do
  match ← get with
  | some observation => pure (.ok (some observation))
  | none =>
    match ← sample with
    | .error error => pure (.error error)
    | .ok none => pure (.ok none)
    | .ok (some observation) =>
      set (some observation)
      pure (.ok (some observation))

def tryPollCached (mutex : Std.Mutex (Option Observation))
    (sample : IO (Except error (Option Observation))) : IO (Except error (Option Observation)) := do
  match ← mutex.tryAtomically (pollCached sample) with
  | none => pure (.ok none)
  | some result => pure result

def cachedPermission (mutex : Std.Mutex (Option Observation)) : IO Bool := do
  let observed ← mutex.tryAtomically get
  pure (permitsRelease (observed.join.map Except.ok))

end RootEffects

private def ActiveChild.waitChecked : ActiveChild → IO (Except IO.Error RootEffects.Observation)
  | .piped child => RootEffects.waitChecked child
  | .stdinClosePending child _ _ => RootEffects.waitChecked child
  | .stdinClosed child _ => RootEffects.waitChecked child

private def ActiveChild.pollChecked : ActiveChild → IO (Except IO.Error (Option RootEffects.Observation))
  | .piped child => RootEffects.pollChecked child
  | .stdinClosePending child _ _ => RootEffects.pollChecked child
  | .stdinClosed child _ => RootEffects.pollChecked child

def RootEffects.ChildWait (semantics : Process.Effect.MonadSemantics IO world)
    (child : StdinEffects.ChildState) (before : world) (observation : RootEffects.Observation)
    (after : world) : Prop := semantics.execute (ActiveChild.waitChecked child) before (.ok observation) after

def RootEffects.ChildPoll (semantics : Process.Effect.MonadSemantics IO world)
    (child : StdinEffects.ChildState) (before : world) (observation : Option RootEffects.Observation)
    (after : world) : Prop := semantics.execute (ActiveChild.pollChecked child) before (.ok observation) after

abbrev StdinEffects.Release := Σ pid, StdinEffects.Receipt pid

private abbrev ChildRelease := StdinEffects.Release

namespace StdinEffects

open Process.Effect

inductive ReleaseOperation : Type → Type where
  | current : ReleaseOperation (Option ChildState)
  | cached : ReleaseOperation (Option Release)
  | publish (release : Release) : ReleaseOperation Unit
  | retain (child : Option ChildState) : ReleaseOperation Unit
  | take (child : IO.Process.Child PipedConfig) :
      ReleaseOperation (Except IO.Error {pair : IO.FS.Handle × IO.Process.Child ClosedStdinConfig //
        Transferred pair.2 pair.1})
  | close (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
      (transferred : Transferred child stdin) : ReleaseOperation (SysResult (Receipt child.pid))

def publishRelease (child : IO.Process.Child ClosedStdinConfig) (receipt : Receipt child.pid) :
    Program ReleaseOperation (Except Error Release) :=
  .call (.publish ⟨child.pid, receipt⟩) fun () =>
    .call (.retain none) fun () => .done (.ok ⟨child.pid, receipt⟩)

def finishRelease (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : Transferred child stdin) (action : String) :
    Program ReleaseOperation (Except Error Release) :=
  .call (.close child stdin transferred) fun result =>
    match result with
    | .ok receipt => publishRelease child receipt
    | .error error => .done (.error (.process action (strerror error)))

/-- Transfer is published before close; cached retirement is published before dropping the child. -/
def releaseProgram (action : String) : Program ReleaseOperation (Except Error Release) :=
  .call .current fun current =>
    match current with
    | none => .call .cached fun released =>
        .done <| match released with
          | some receipt => .ok receipt
          | none => .error (.process action "child release evidence is unavailable")
    | some (.stdinClosed child receipt) => publishRelease child receipt
    | some (.stdinClosePending child stdin transferred) => finishRelease child stdin transferred action
    | some (.piped child) => .call (.take child) fun result =>
        match result with
        | .error error => .done (.error (.process action (toString error)))
        | .ok taken =>
            .call (.retain (some (.stdinClosePending taken.val.2 taken.val.1 taken.property))) fun () =>
              finishRelease taken.val.2 taken.val.1 taken.property action

def finishInput (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : Transferred child stdin) (action : String) : Program ReleaseOperation (Except Error Unit) :=
  .call (.close child stdin transferred) fun result =>
    match result with
    | .error error => .done (.error (.process action (strerror error)))
    | .ok receipt => .call (.retain (some (.stdinClosed child receipt))) fun () => .done (.ok ())

def closeInputProgram (action : String) : Program ReleaseOperation (Except Error Unit) :=
  .call .current fun current =>
    match current with
    | none => .done (.error (.process action "managed process is already complete"))
    | some (.stdinClosed _ _) => .done (.ok ())
    | some (.stdinClosePending child stdin transferred) => finishInput child stdin transferred action
    | some (.piped child) => .call (.take child) fun result =>
      match result with
      | .error error => .done (.error (.process action (toString error)))
      | .ok taken =>
        .call (.retain (some (.stdinClosePending taken.val.2 taken.val.1 taken.property))) fun () =>
          finishInput taken.val.2 taken.val.1 taken.property action

def invokeRelease (released : Std.Mutex (Option Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) :
    {α : Type} → ReleaseOperation α → Std.AtomicT (Option ChildState) IO α
  | _, .current => get
  | _, .cached => released.atomically get
  | _, .publish release => released.atomically do set (some release)
  | _, .retain child => set child
  | _, .take child => takeChecked child
  | _, .close child stdin transferred =>
      closeChecked closeHandle child stdin transferred

def releaseCached (released : Std.Mutex (Option Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (action : String) :
    Std.AtomicT (Option ChildState) IO (Except Error Release) := do
  pure (← (releaseProgram action).interpret (invokeRelease released closeHandle)).val

def closeInput (released : Std.Mutex (Option Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (action : String) :
    Std.AtomicT (Option ChildState) IO (Except Error Unit) := do
  pure (← (closeInputProgram action).interpret (invokeRelease released closeHandle)).val

def releaseChecked
    (children : Std.Mutex (Option ChildState))
    (released : Std.Mutex (Option Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (action : String) :
    IO (Except Error Release) := do
  let result ← children.tryAtomically do
    try StdinEffects.releaseCached released closeHandle action
    catch error => pure (.error (.process action (toString error)))
  pure (result.getD (.error (.process action "stdin is busy")))

end StdinEffects

inductive ContainmentEffects.Target where
  | local (child : IO.Process.Child PipedConfig)
      (rootExit : Std.Mutex (Option RootEffects.Observation))
  | guarded (registration : Registration) (beforeProbe : IO Unit) (mayRelease : IO Bool)
  | inactive

def ContainmentEffects.body : Std.AtomicT ContainmentEffects.Target IO Unit := do
  let current ← get
  set ContainmentEffects.Target.inactive
  match current with
  | .local child rootExit =>
      (rootExit.atomically (do
        RootEffects.signalLocalChecked (← get) child.pid) : IO Unit)
  | .guarded registration beforeProbe mayRelease =>
      discard <| registration.terminateObservingRootReady beforeProbe mayRelease
  | .inactive => pure ()

def ContainmentEffects.run (target : Std.Mutex ContainmentEffects.Target) : IO Unit :=
  target.atomically ContainmentEffects.body

private abbrev TerminationTarget := ContainmentEffects.Target
private def containTarget := ContainmentEffects.run

namespace PumpEffects

open Process.Effect

inductive ReadOperation : Type → Type where
  | read (source : IO.FS.Handle) : ReadOperation (SysResult ByteArray)
  | write (log : Fd) (bytes : ByteArray) : ReadOperation (SysResult Unit)
  | sink (bytes : ByteArray) : ReadOperation (Except IO.Error Unit)
  | endCallback : ReadOperation (Except IO.Error Unit)

def step (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (hasSink hasEnd : Bool) (count : Nat) :
    Program ReadOperation (Sum (Except Error Nat) Nat) :=
  .call (.read source) fun read =>
    match read with
    | .error error =>
        if error == Errno.interrupted then .done (.inr count)
        else .done (.inl (.error (.pump stream s!"read failed: {strerror error}")))
    | .ok bytes =>
        if bytes.isEmpty then
          if hasEnd then .call .endCallback fun ended =>
            .done (.inl (match ended with
              | .ok () => .ok count
              | .error error => .error (.pump stream s!"end callback failed: {error}")))
          else .done (.inl (.ok count))
        else .call (.write log bytes) fun written =>
          match written with
          | .error error => .done (.inl (.error (.pump stream s!"log write failed: {strerror error}")))
          | .ok () =>
              if hasSink then .call (.sink bytes) fun delivered =>
                .done (match delivered with
                  | .ok () => .inr (count + bytes.size)
                  | .error error => .inl (.error (.pump stream s!"sink failed after log write: {error}")))
              else .done (.inr (count + bytes.size))

def machine (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (hasSink hasEnd : Bool) : Machine ReadOperation Nat (Except Error Nat) :=
  ⟨step stream source log hasSink hasEnd⟩

def EndTrace (source : IO.FS.Handle) (hasEnd : Bool) (bytes : ByteArray) :
    List (Event ReadOperation) :=
  [⟨_, .read source, .ok bytes⟩] ++
    if hasEnd then [⟨_, .endCallback, .ok ()⟩] else []

private theorem step_success_ends
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool)
    (count result : Nat) (trace : List (Event ReadOperation))
    (execution : Executes (step stream source log hasSink hasEnd count) trace (.inl (.ok result))) :
    ∃ bytes, bytes.isEmpty = true ∧ trace = EndTrace source hasEnd bytes := by
  cases execution with
  | call execution =>
    rename_i tail read
    cases read with
    | error error =>
      dsimp only at execution
      split at execution <;> cases execution
    | ok bytes =>
      dsimp only at execution
      split at execution
      · rename_i empty
        cases hasEnd with
        | false => cases execution; exact ⟨bytes, empty, rfl⟩
        | true =>
          cases execution with
          | call execution =>
            rename_i tail ended
            cases ended with
            | error error => cases execution
            | ok value =>
              cases value
              cases execution
              exact ⟨bytes, empty, rfl⟩
      · cases execution with
        | call execution =>
          rename_i tail written
          cases written with
          | error error => cases execution
          | ok value =>
            cases value
            dsimp only at execution
            split at execution
            · cases execution with
              | call execution =>
                rename_i tail delivered
                cases delivered with
                | error error => cases execution
                | ok value => cases value; cases execution
            · cases execution

/-- A successful pump body ends at native EOF, after its optional EOF callback returns. -/
theorem body_success_drained
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool)
    (initial count : Nat) (trace : List (Event ReadOperation))
    (execution : (machine stream source log hasSink hasEnd).Executes initial trace (.ok count)) :
    ∃ preceding bytes, bytes.isEmpty = true ∧ trace = preceding ++ EndTrace source hasEnd bytes := by
  generalize returned : Except.ok count = result at execution
  induction execution with
  | done execution =>
    rw [← returned] at execution
    obtain ⟨bytes, empty, ended⟩ := step_success_ends _ _ _ _ _ _ _ _ execution
    exact ⟨[], bytes, empty, ended⟩
  | next _ _ ih =>
    obtain ⟨preceding, bytes, empty, ended⟩ := ih returned
    exact ⟨_, bytes, empty, by rw [ended, List.append_assoc]⟩

def invokeRead (sink : Option Sink) (endAction : Option (IO Unit)) :
    {α : Type} → ReadOperation α → IO α
  | _, .read source => handleReadSome source (UInt32.ofNat pumpChunkBytes)
  | _, .write log bytes => writeAll log bytes
  | _, .sink bytes => do
      try
        if let some sink := sink then sink bytes
        pure (.ok ())
      catch error => pure (.error error)
  | _, .endCallback => do
      try
        if let some action := endAction then action
        pure (.ok ())
      catch error => pure (.error error)

inductive Operation : Type → Type where
  | body (stream : OutputStream) (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool) :
      Operation {result : Except Error Nat // ∃ trace,
        (machine stream source log hasSink hasEnd).Executes 0 trace result}
  | sync (log : Fd) : Operation (SysResult Unit)
  | close (log : Fd) : Operation (SysResult Unit)
  | contain : Operation Unit

def program (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (hasSink hasEnd : Bool) : Program Operation (Except Error Nat) :=
  .call (.body stream source log hasSink hasEnd) fun body =>
    .call (.sync log) fun synced => .call (.close log) fun closed =>
      let result : Except Error Nat := match body.val, synced, closed with
        | .error error, _, _ => .error error
        | .ok _, .error error, _ => .error (.pump stream s!"log fsync failed: {strerror error}")
        | .ok _, .ok (), .error error => .error (.pump stream s!"log close failed: {strerror error}")
        | .ok count, .ok (), .ok () => .ok count
      match result with
      | .error _ => .call .contain fun _ => .done result
      | .ok _ => .done result

/-- Successful pump results retain both the checked body and the exact log close. -/
theorem success_closed
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool)
    (count : Nat) (trace : List (Event Operation))
    (execution : Executes (program stream source log hasSink hasEnd) trace (.ok count)) :
    (∃ bodyTrace, (machine stream source log hasSink hasEnd).Executes 0 bodyTrace (.ok count)) ∧
      ∃ preceding, trace = List.append preceding [⟨_, .sync log, .ok ()⟩, ⟨_, .close log, .ok ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail body
    rcases body with ⟨body, certificate⟩
    cases execution with
    | call execution =>
      rename_i tail synced
      cases execution with
      | call execution =>
        rename_i tail closed
        cases body with
        | error error => cases execution with | call execution => cases execution
        | ok actual =>
          cases synced with
          | error error => cases execution with | call execution => cases execution
          | ok value =>
            cases value
            cases closed with
            | error error => cases execution with | call execution => cases execution
            | ok value =>
              cases value
              cases execution
              exact ⟨certificate,
                [⟨_, .body stream source log hasSink hasEnd, ⟨.ok count, certificate⟩⟩], rfl⟩

theorem success_exact (stream : OutputStream) (source : IO.FS.Handle) (log : Fd)
    (hasSink hasEnd : Bool) (count : Nat) (trace : List (Event Operation))
    (execution : Executes (program stream source log hasSink hasEnd) trace (.ok count)) :
    ∃ body : { result : Except Error Nat // ∃ trace,
      (machine stream source log hasSink hasEnd).Executes 0 trace result },
      body.val = .ok count ∧
      trace = [⟨_, .body stream source log hasSink hasEnd, body⟩,
        ⟨_, .sync log, .ok ()⟩, ⟨_, .close log, .ok ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail body
    rcases body with ⟨body, certificate⟩
    cases execution with
    | call execution =>
      rename_i tail synced
      cases execution with
      | call execution =>
        rename_i tail closed
        cases body with
        | error error => cases execution with | call execution => cases execution
        | ok actual =>
          cases synced with
          | error error => cases execution with | call execution => cases execution
          | ok value =>
            cases value
            cases closed with
            | error error => cases execution with | call execution => cases execution
            | ok value =>
              cases value
              cases execution
              exact ⟨⟨.ok count, certificate⟩, rfl, rfl⟩

def source (child : IO.Process.Child PipedConfig) : OutputStream → IO.FS.Handle
  | .stdout => child.stdout
  | .stderr => child.stderr

structure Success (stream : OutputStream) where
  rootPid : UInt32
  log : Fd
  count : Nat
  completed : ∃ (child : IO.Process.Child PipedConfig) (hasSink hasEnd : Bool)
    (trace : List (Event Operation)), child.pid = rootPid ∧
      Executes (program stream (source child stream) log hasSink hasEnd) trace (.ok count)

def invoke (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit) :
    {α : Type} → Operation α → IO α
  | _, .body stream source log hasSink hasEnd =>
      (machine stream source log hasSink hasEnd).interpret (invokeRead sink endAction) 0
  | _, .sync log => fsync log
  | _, .close log => close log
  | _, .contain => do try contain catch _ => pure ()

end PumpEffects

def runPump
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit))
    (contain : IO Unit) :
    IO (Except Error (PumpEffects.Success stream)) := do
  let result ← (PumpEffects.program stream (PumpEffects.source child stream) log
    sink.isSome endAction.isSome).interpret (PumpEffects.invoke sink endAction contain)
  match outcome : result.val with
  | .error error => pure (.error error)
  | .ok count => pure (.ok ⟨child.pid, log, count, by
      obtain ⟨trace, execution⟩ := result.property
      exact ⟨child, sink.isSome, endAction.isSome, trace, rfl, outcome ▸ execution⟩⟩)

namespace PumpEffects

/-- The exact worker supplied to `asTask` and the exact task joined for this success. -/
structure Delivered (stream : OutputStream) extends Success stream where
  joined : ∃ (child : IO.Process.Child PipedConfig) (sink : Option Sink)
    (endAction : Option (IO Unit)) (contain : IO Unit)
    (task : Task (Except IO.Error (Except Error (Success stream))))
    (started waited : List (Process.Effect.Event (Process.Effect.TaskEffects.Operation
      (Except Error (Success stream))))),
    child.pid = toSuccess.rootPid ∧
    Process.Effect.Executes (Process.Effect.TaskEffects.startProgram
      (runPump child stream toSuccess.log sink endAction contain)) started task ∧
    Process.Effect.Executes (Process.Effect.TaskEffects.joinProgram task) waited (.ok (.ok toSuccess))

theorem Delivered.task_provenance (delivered : Delivered stream) :
    ∃ (child : IO.Process.Child PipedConfig) (sink : Option Sink)
      (endAction : Option (IO Unit)) (contain : IO Unit)
      (task : Task (Except IO.Error (Except Error (Success stream))))
      (started waited : List (Process.Effect.Event (Process.Effect.TaskEffects.Operation
        (Except Error (Success stream))))),
      child.pid = delivered.rootPid ∧
      Process.Effect.Executes (Process.Effect.TaskEffects.startProgram
        (runPump child stream delivered.log sink endAction contain)) started task ∧
      Process.Effect.Executes (Process.Effect.TaskEffects.joinProgram task) waited
        (.ok (.ok delivered.toSuccess)) := delivered.joined

end PumpEffects

structure PumpEffects.Worker (stream : OutputStream) where
  private mk ::
  rootPid : UInt32
  log : Fd
  task : Task (Except IO.Error (Except Error (PumpEffects.Success stream)))
  started : ∃ (child : IO.Process.Child PipedConfig) (sink : Option Sink)
    (endAction : Option (IO Unit)) (contain : IO Unit)
    (trace : List (Process.Effect.Event (Process.Effect.TaskEffects.Operation
      (Except Error (PumpEffects.Success stream))))), child.pid = rootPid ∧
    Process.Effect.Executes (Process.Effect.TaskEffects.startProgram
      (runPump child stream log sink endAction contain)) trace task

def PumpEffects.startWorker
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit))
    (contain : IO Unit) : BaseIO (PumpEffects.Worker stream) := do
  let checked ← (Process.Effect.TaskEffects.startProgram
    (runPump child stream log sink endAction contain)).interpret
      Process.Effect.TaskEffects.invoke
  pure ⟨child.pid, log, checked.val, by
    obtain ⟨trace, execution⟩ := checked.property
    exact ⟨child, sink, endAction, contain, trace, rfl, execution⟩⟩

def PumpEffects.startPublished
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) : IO (PumpEffects.Worker stream) := do
  let worker ← PumpEffects.startWorker child stream log sink endAction contain
  destination.set (some worker)
  pure worker

private abbrev PumpTask := PumpEffects.Worker

def PumpEffects.finishedError (task : PumpEffects.Worker stream) : IO (Option Error) := do
  if !(← IO.hasFinished task.task) then pure none
  else
    match ← IO.wait task.task with
    | .error error => pure (some (.process "pump task" (toString error)))
    | .ok (.error error) => pure (some error)
    | .ok (.ok _) => pure none

namespace StartupEffects

open Process.Effect

abbrev Result (directory : Fd) (name : String) (pid : UInt32) :=
  Except Error (ReadyEffects.Accepted directory name pid)

inductive Operation (directory : Fd) (name : String) (pid : UInt32) : Type → Type where
  | pumpError (stream : OutputStream) : Operation directory name pid (Option Error)
  | poll : Operation directory name pid (Except IO.Error (Option RootEffects.Observation))
  | ready : Operation directory name pid {result : Except Error Bool //
      ∃ trace, Executes (ReadyEffects.program directory name pid) trace result}
  | clock : Operation directory name pid Nat
  | sleep : Operation directory name pid Unit
  | raise (error : IO.Error) : Operation directory name pid Empty

def step (directory : Fd) (name : String) (pid : UInt32) (deadline timeout : Nat) :
    Program (Operation directory name pid) (Sum (Result directory name pid) Unit) :=
  .call (.pumpError .stdout) fun stdout =>
    match stdout with
    | some error => .done (.inl (.error error))
    | none => .call (.pumpError .stderr) fun stderr =>
      match stderr with
      | some error => .done (.inl (.error error))
      | none => .call .poll fun polled =>
        match polled with
        | .error error => .call (.raise error) fun impossible => nomatch impossible
        | .ok (some observation) => .done (.inl (.error (.childExitedBeforeReady observation.exitCode)))
        | .ok none => .call .ready fun readiness =>
          match returned : readiness.val with
          | .error error => .done (.inl (.error error))
          | .ok true => .done (.inl (.ok ⟨(), by simpa only [returned] using readiness.property⟩))
          | .ok false => .call .clock fun now =>
            if now ≥ deadline then .done (.inl (.error (.startupTimedOut timeout)))
            else .call .sleep fun () => .done (.inr ())

def machine (directory : Fd) (name : String) (pid : UInt32) (deadline timeout : Nat) :
    Machine (Operation directory name pid) Unit (Result directory name pid) :=
  ⟨fun _ => step directory name pid deadline timeout⟩

def invoke (child : IO.Process.Child PipedConfig) (directory : Fd) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) :
    {α : Type} → Operation directory name child.pid α → IO α
  | _, .pumpError .stdout => PumpEffects.finishedError stdout
  | _, .pumpError .stderr => PumpEffects.finishedError stderr
  | _, .poll => rootExit.atomically (RootEffects.pollCached (RootEffects.pollChecked child))
  | _, .ready => readReady directory name child.pid
  | _, .clock => IO.monoNanosNow
  | _, .sleep => IO.sleep (UInt32.ofNat readyPollIntervalMs)
  | _, .raise error => throw error

def awaitUntil (child : IO.Process.Child PipedConfig) (directory : Fd) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (deadline timeout : Nat) : IO (Result directory name child.pid) := do
  pure (← (machine directory name child.pid deadline timeout).interpret (invoke child directory name stdout stderr rootExit) ()).val

end StartupEffects

private def awaitReadyUntil := StartupEffects.awaitUntil

def StartupEffects.awaitReady
    (child : IO.Process.Child PipedConfig) (runtimeDirectory : Fd)
    (readyName : String) (stdoutPump : PumpEffects.Worker .stdout) (stderrPump : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (timeoutMs : Nat) :
    IO (Except Error (ReadyEffects.Accepted runtimeDirectory readyName child.pid)) := do
  let started ← IO.monoNanosNow
  awaitReadyUntil child runtimeDirectory readyName stdoutPump stderrPump rootExit
    (started + timeoutMs * 1_000_000) timeoutMs

private def awaitReady := StartupEffects.awaitReady

def PumpEffects.waitWorker (task : PumpEffects.Worker stream) : IO (Except Error (PumpEffects.Delivered stream)) := do
  let checked ← (Process.Effect.TaskEffects.joinProgram task.task).interpret
    Process.Effect.TaskEffects.invoke
  match returned : checked.val with
  | .error error => pure (.error (.process "wait for pump" (toString error)))
  | .ok (.error error) => pure (.error error)
  | .ok (.ok success) =>
      if rootMatches : task.rootPid = success.rootPid then
        if logMatches : task.log = success.log then
          pure (.ok ⟨success, by
            obtain ⟨child, sink, endAction, contain, started, sameRoot, launched⟩ := task.started
            obtain ⟨waited, joined⟩ := checked.property
            refine ⟨child, sink, endAction, contain, task.task, started, waited,
              sameRoot.trans rootMatches, ?_, ?_⟩
            · simpa only [logMatches] using launched
            · simpa only [returned] using joined⟩)
        else pure (.error (.process "wait for pump" "joined worker log identity mismatch"))
      else pure (.error (.process "wait for pump" "joined worker root identity mismatch"))

private def waitPump := @PumpEffects.waitWorker

namespace PumpEffects.AwaitEffects

open Process.Effect

abbrev Result := Except Error (Delivered .stdout × Delivered .stderr)

inductive Operation : Type → Type where
  | finished (stream : OutputStream) : Operation Bool
  | join (stream : OutputStream) : Operation (Except Error (Delivered stream))
  | clock : Operation Nat
  | sleep : Operation Unit

def step (deadlineNanos timeoutMs : Nat) : Program Operation (Sum Result Unit) :=
  .call (.finished .stdout) fun stdoutDone =>
    .call (.finished .stderr) fun stderrDone =>
      if stdoutDone && stderrDone then
        .call (.join .stdout) fun stdout => .call (.join .stderr) fun stderr =>
          .done (.inl (match stdout, stderr with
            | .ok stdout, .ok stderr => .ok (stdout, stderr)
            | .error error, _ | _, .error error => .error error))
      else .call .clock fun now =>
        if now ≥ deadlineNanos then .done (.inl (.error (.pumpDrainTimedOut timeoutMs)))
        else .call .sleep fun _ => .done (.inr ())

def machine (deadlineNanos timeoutMs : Nat) : Machine Operation Unit Result :=
  ⟨fun _ => step deadlineNanos timeoutMs⟩

def invoke (stdout : Worker .stdout) (stderr : Worker .stderr) :
    {α : Type} → Operation α → IO α
  | _, .finished .stdout => IO.hasFinished stdout.task
  | _, .finished .stderr => IO.hasFinished stderr.task
  | _, .join .stdout => waitWorker stdout
  | _, .join .stderr => waitWorker stderr
  | _, .clock => IO.monoNanosNow
  | _, .sleep => IO.sleep 1

def awaitUntil (stdout : Worker .stdout) (stderr : Worker .stderr)
    (deadlineNanos timeoutMs : Nat) : IO Result := do
  pure (← (machine deadlineNanos timeoutMs).interpret (invoke stdout stderr) ()).val

end PumpEffects.AwaitEffects

private def awaitPumpTasksUntil := PumpEffects.AwaitEffects.awaitUntil

def PumpEffects.awaitWorkers
    (stdoutPump : PumpEffects.Worker .stdout) (stderrPump : PumpEffects.Worker .stderr) (timeoutMs : Nat) :
    IO (Except Error (PumpEffects.Delivered .stdout × PumpEffects.Delivered .stderr)) := do
  let started ← IO.monoNanosNow
  awaitPumpTasksUntil stdoutPump stderrPump
    (started + timeoutMs * 1_000_000) timeoutMs

private def awaitPumpTasks := PumpEffects.awaitWorkers

def StateEffects.advance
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

private def advanceState := StateEffects.advance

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

namespace RuntimeDirectoryEffects

open Process.Effect

inductive Operation : Type → Type where
  | remove (directory : Fd) (name action : String) : Operation (Except Error Unit)
  | publishRelease : Operation Unit
  | close (directory : Fd) : Operation (Except Error Unit)

/-- Names are attempted before custody transfer; close is attempted even if unlink failed. -/
def program (directory : Fd) (readyName : String) : Program Operation (Except Error Unit) :=
  .call (.remove directory readyName "remove ready file") fun ready =>
    .call (.remove directory (ProcessGuard.readyTemporaryName readyName) "remove ready temporary") fun temporary =>
      .call .publishRelease fun _ => .call (.close directory) fun closed =>
        .done <| match ready, temporary, closed with
          | .error error, _, _ => .error error
          | .ok (), .error error, _ => .error error
          | .ok (), .ok (), result => result

def Operation.Closes (directory : Fd) : {α : Type} → Operation α → Prop
  | _, .close actual => actual = directory
  | _, _ => False

/-- A close, including a nonreturning close, follows publication of consumed custody. -/
theorem close_requires_transfer (directory : Fd) (readyName : String)
    (trace : List (Event Operation))
    (invocation : InvokesWhere (Operation.Closes directory) (program directory readyName) trace) :
    ∃ ready temporary,
      trace = [⟨_, .remove directory readyName "remove ready file", ready⟩,
        ⟨_, .remove directory (ProcessGuard.readyTemporaryName readyName) "remove ready temporary", temporary⟩,
        ⟨_, .publishRelease, ()⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail ready
    cases invocation with
    | here impossible => cases impossible
    | step invocation =>
      rename_i tail temporary
      cases invocation with
      | here impossible => cases impossible
      | step invocation =>
        rename_i tail published
        cases published
        cases invocation with
        | here _ => exact ⟨ready, temporary, rfl⟩
        | step invocation => cases invocation

theorem success_closed (directory : Fd) (readyName : String)
    (trace : List (Event Operation))
    (execution : Executes (program directory readyName) trace (.ok ())) :
    trace = [⟨_, .remove directory readyName "remove ready file", .ok ()⟩,
      ⟨_, .remove directory (ProcessGuard.readyTemporaryName readyName) "remove ready temporary", .ok ()⟩,
      ⟨_, .publishRelease, ()⟩, ⟨_, .close directory, .ok ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail ready
    cases execution with
    | call execution =>
      rename_i tail temporary
      cases execution with
      | call execution =>
        rename_i tail published
        cases published
        cases execution with
        | call execution =>
          rename_i tail closed
          cases ready with
          | error error => cases execution
          | ok ready =>
            cases ready
            cases temporary with
            | error error => cases execution
            | ok temporary =>
              cases temporary
              cases execution
              rfl

/-- Stored with the cached result, so replaying success retains the original close evidence. -/
structure Result (directory : Fd) (readyName : String) where
  value : Except Error Unit
  closed : value = .ok () → ∃ trace, Executes (program directory readyName) trace (.ok ())

def Result.error (directory : Fd) (readyName : String) (error : Error) : Result directory readyName :=
  ⟨.error error, by intro impossible; cases impossible⟩

end RuntimeDirectoryEffects

inductive RuntimeDirectoryEffects.CacheState (directory : Fd) (readyName : String) where
  /-- The exact directory descriptor remains callable authority. -/
  | owned
  /--
  The close operation has been selected.  This state is published before the
  syscall because an error return may still have consumed the Linux fd number.
  -/
  | releaseInProgress
  /-- The one allowed close attempt completed; its stable result is replayed. -/
  | released (result : RuntimeDirectoryEffects.Result directory readyName)

namespace RuntimeDirectoryEffects

/-- Serialized cache body; only the owned branch executes the directory program. -/
def cached (directory : Fd) (readyName : String)
    (invoke : {α : Type} → Operation α → Std.AtomicT (CacheState directory readyName) IO α) :
    Std.AtomicT (CacheState directory readyName) IO (Result directory readyName) := do
  match ← get with
  | .released result => pure result
  | .releaseInProgress =>
      pure (.error directory readyName (.process "close runtime directory"
        "runtime-directory release was interrupted after ownership transfer"))
  | .owned =>
      let completed ← (program directory readyName).interpret invoke
      let result : Result directory readyName :=
        ⟨completed.val, by
          intro success
          obtain ⟨trace, execution⟩ := completed.property
          exact ⟨trace, success ▸ execution⟩⟩
      set (CacheState.released result)
      pure result

end RuntimeDirectoryEffects

private abbrev RuntimeDirectoryState := RuntimeDirectoryEffects.CacheState

private structure RuntimeDirectoryOwner where
  descriptor : Fd
  readyName : String
  closeDescriptor : Fd → IO (SysResult Unit)
  state : Std.Mutex (RuntimeDirectoryState descriptor readyName)

def RuntimeDirectoryEffects.invoke (ownedDirectory : Fd) (readyName : String)
    (closeDescriptor : Fd → IO (SysResult Unit)) : {α : Type} →
    RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryEffects.CacheState ownedDirectory readyName) IO α
  | _, .remove directory name action => do
      try removeReadyAs directory name action
      catch error => pure (.error (.process action (toString error)))
  | _, .publishRelease => set (RuntimeDirectoryEffects.CacheState.releaseInProgress :
      RuntimeDirectoryEffects.CacheState ownedDirectory readyName)
  | _, .close directory => do
      try
        match ← closeDescriptor directory with
        | .ok () => pure (.ok ())
        | .error error => pure (.error (.fileSystem "close runtime directory" error))
      catch error => pure (.error (.process "close runtime directory" (toString error)))

namespace RuntimeDirectoryOwner

private def invoke (owner : RuntimeDirectoryOwner) : {α : Type} →
    RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryState owner.descriptor owner.readyName) IO α :=
  RuntimeDirectoryEffects.invoke owner.descriptor owner.readyName owner.closeDescriptor

/--
Remove both names owned by this launch and consume the runtime-directory
descriptor.  The deterministic temporary name bounds crash cleanup without
scanning or touching another launch's entries.  Both unlink attempts and the
close run even after an earlier failure, and the descriptor is never retried
after ownership transfer.  Later callers receive the exact cached outcome
instead of acting on a potentially reused fd number.
-/
private def releaseChecked (owner : RuntimeDirectoryOwner) :
    IO (RuntimeDirectoryEffects.Result owner.descriptor owner.readyName) :=
  owner.state.atomically (RuntimeDirectoryEffects.cached owner.descriptor owner.readyName owner.invoke)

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

/-- Each successful retained-launch guard settlement records its exact wire authority. -/
inductive LaunchCustodyReceipt where
  | unregistered
  | aborted (group : ProcessGroupId) (token : ProcessGuard.RegistrationToken)
      (registered : Nonempty (Guard.Client.Client.Registered group token))
      (receipt : Guard.Client.Client.Acknowledged (.abort token))
  | released (group : ProcessGroupId) (token : ProcessGuard.RegistrationToken)
      (registered : Nonempty (Guard.Client.Client.Registered group token))
      (confirmed : Nonempty (Guard.Client.Client.Acknowledged (.confirm token)))
      (receipt : Guard.Registration.ReleaseEffects.Released token)

def LaunchCustodyReceipt.groupMatches (receipt : LaunchCustodyReceipt) (pid : UInt32) : Bool :=
  match receipt with
  | .unregistered => true
  | .aborted group _ _ _ | .released group _ _ _ _ => group.value == pid

/-- Checked settlement of the concrete resources retained after a failed launch. -/
structure LaunchCompletion where
  private mk ::
  root : RootEffects.Observation
  stdout : PumpEffects.Delivered .stdout
  stderr : PumpEffects.Delivered .stderr
  custody : LaunchCustodyReceipt
  custodyRoot : custody.groupMatches root.pid = true
  directory : Fd
  readyName : String
  childClosed : Nonempty (StdinEffects.Receipt root.pid)
  stdoutRoot : stdout.rootPid = root.pid
  stderrRoot : stderr.rootPid = root.pid
  runtimeClosed : ∃ trace, Process.Effect.Executes
    (RuntimeDirectoryEffects.program directory readyName) trace (.ok ())

private structure RetainedLaunchResources where
  rootPid : UInt32
  child : Std.Mutex (Option ActiveChild)
  childRelease : Std.Mutex (Option ChildRelease)
  rootExitObserved : Std.Mutex (Option RootEffects.Observation)
  closeStdinHandle : IO.FS.Handle → IO (SysResult Unit)
  target : Std.Mutex TerminationTarget
  stdoutLog : Fd
  stderrLog : Fd
  stdoutPump : IO.Ref (Option (PumpTask .stdout))
  stderrPump : IO.Ref (Option (PumpTask .stderr))
  runtimeDirectory : RuntimeDirectoryOwner
  custody : IO.Ref RetainedLaunchCustody
  supervisor : Std.Mutex State
  drainTimeoutMs : Nat
  containmentTask : Std.Mutex (Option (Task (Except IO.Error Unit)))
  completion : Std.Mutex (Option LaunchCompletion)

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
    (resources : RetainedLaunchResources) : IO Unit :=
  resources.rootExitObserved.atomically do
    let observed ← get
    resources.child.atomically do
      match ← get with
      | none => pure ()
      | some child => try RootEffects.signalLocalChecked observed child.pid catch _ => pure ()

private def sampleChildExit
    (children : Std.Mutex (Option ActiveChild)) : IO (Except Error RootEffects.Observation) := do
      match ← children.atomically get with
      | none =>
          pure (.error (.process "wait for retained launch child"
            "child ownership was released before root exit was observed"))
      | some child =>
          match ← child.waitChecked with
          | .ok observation => pure (.ok observation)
          | .error error =>
              pure (.error (.process "wait for retained launch child"
              (toString error)))

private def RetainedLaunchResources.sampleRootExit
    (resources : RetainedLaunchResources) : IO (Except Error RootEffects.Observation) :=
  sampleChildExit resources.child

private def RetainedLaunchResources.ensureRootExit
    (resources : RetainedLaunchResources) : IO (Except Error RootEffects.Observation) :=
  resources.rootExitObserved.atomically (RootEffects.waitCached resources.sampleRootExit)

private def sampleChildPoll
    (children : Std.Mutex (Option ActiveChild)) : IO (Except IO.Error (Option RootEffects.Observation)) := do
    match ← children.tryAtomically get with
    | none | some none => pure (.ok none)
    | some (some child) => child.pollChecked

private def RetainedLaunchResources.sampleRootPoll
    (resources : RetainedLaunchResources) : IO (Except IO.Error (Option RootEffects.Observation)) :=
  sampleChildPoll resources.child

private def RetainedLaunchResources.observeRootExit
  (resources : RetainedLaunchResources) : IO Unit := do
  discard <| RootEffects.tryPollCached resources.rootExitObserved resources.sampleRootPoll

private def RetainedLaunchResources.rootReaped
    (resources : RetainedLaunchResources) : IO Bool :=
  RootEffects.cachedPermission resources.rootExitObserved

private def RetainedLaunchResources.releaseExitedChildHandles
    (resources : RetainedLaunchResources) : IO (Except Error ChildRelease) :=
  StdinEffects.releaseChecked resources.child resources.childRelease
    resources.closeStdinHandle "close retained launch child stdin"

private def RetainedLaunchResources.settleChild
    (resources : RetainedLaunchResources) :
    IO (Except Error (Σ root : RootEffects.Observation, StdinEffects.Receipt root.pid)) := do
  match ← resources.ensureRootExit with
  | .error error => pure (.error error)
  | .ok root =>
      match ← resources.releaseExitedChildHandles with
      | .error error => pure (.error error)
      | .ok ⟨pid, receipt⟩ =>
          if same : pid = root.pid then pure (.ok ⟨root, same ▸ receipt⟩)
          else pure (.error (.process "settle retained launch child" "reaped child identity mismatch"))

private def RetainedLaunchResources.releaseRuntimeAfterChild (resources : RetainedLaunchResources)
    (child : Except Error (Σ root : RootEffects.Observation, StdinEffects.Receipt root.pid)) :
    IO (RuntimeDirectoryEffects.Result resources.runtimeDirectory.descriptor
      resources.runtimeDirectory.readyName) :=
  match child with
  | .ok _ => resources.runtimeDirectory.releaseChecked
  | .error error => do
    match ← resources.rootExitObserved.atomically get with
    | some _ => resources.runtimeDirectory.releaseChecked
    | none => pure (.error resources.runtimeDirectory.descriptor resources.runtimeDirectory.readyName error)

def LaunchCleanupOwner.ObservesRoot (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error RootEffects.Observation)
    (after : world) : Prop :=
  semantics.execute owner.resources.ensureRootExit before result after

def LaunchCleanupOwner.SamplesRoot (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error RootEffects.Observation)
    (after : world) : Prop := semantics.execute owner.resources.sampleRootExit before result after

def LaunchCleanupOwner.ReadsChild (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (child : StdinEffects.ChildState) (after : world) : Prop :=
  semantics.execute (owner.resources.child.atomically get) before (some child) after

def LaunchCleanupOwner.TryReadsChild (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (child : StdinEffects.ChildState) (after : world) : Prop :=
  semantics.execute (owner.resources.child.tryAtomically get) before (some (some child)) after

def LaunchCleanupOwner.ChildCell (owner : LaunchCleanupOwner)
    (property : Std.Mutex (Option StdinEffects.ChildState) → Prop) : Prop := property owner.resources.child

def LaunchCleanupOwner.RootControl (owner : LaunchCleanupOwner)
    (property : Std.Mutex (Option RootEffects.Observation) → IO (Except Error RootEffects.Observation) → Prop) : Prop :=
  property owner.resources.rootExitObserved owner.resources.sampleRootExit

def LaunchCleanupOwner.RootProducersControl (owner : LaunchCleanupOwner)
    (property : IO (Except Error RootEffects.Observation) →
      IO (Except IO.Error (Option RootEffects.Observation)) → Prop) : Prop :=
  property owner.resources.sampleRootExit owner.resources.sampleRootPoll

def LaunchCleanupOwner.ReleasesChild (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error StdinEffects.Release)
    (after : world) : Prop :=
  semantics.execute owner.resources.releaseExitedChildHandles before result after

def LaunchCleanupOwner.ChildReleaseControl (owner : LaunchCleanupOwner)
    (property : Std.Mutex (Option StdinEffects.ChildState) → Std.Mutex (Option StdinEffects.Release) →
      (IO.FS.Handle → IO (SysResult Unit)) → String → Prop) : Prop :=
  property owner.resources.child owner.resources.childRelease owner.resources.closeStdinHandle
    "close retained launch child stdin"

def LaunchCleanupOwner.SettlesChild (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world)
    (result : Except Error (Σ root : RootEffects.Observation, StdinEffects.Receipt root.pid))
    (after : world) : Prop :=
  semantics.execute owner.resources.settleChild before result after

private def RetainedLaunchResources.containBestEffort
    (resources : RetainedLaunchResources) : IO Unit := do
  match ← resources.custody.get with
  | .local => pure ()
  | .guarded registration =>
      discard <| registration.terminateObservingRootReady
        resources.observeRootExit resources.rootReaped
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
  resources.target.atomically do set ContainmentEffects.Target.inactive
  let childSettled ← resources.settleChild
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
  discard <| resources.releaseRuntimeAfterChild childSettled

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
    (owner : LaunchCleanupOwner) : IO (Except Error LaunchCustodyReceipt) := do
  match ← owner.resources.custody.get with
  | .local => pure (.ok .unregistered)
  | .guarded registration =>
      match fromRegistrar (← registration.terminateObservingRootReady
          owner.resources.observeRootExit owner.resources.rootReaped) with
      | .error error => pure (.error error)
      | .ok () =>
          match ← registration.releaseReceipt with
          | .error error => pure (.error (.registrar error))
          | .ok receipt =>
              let evidence := registration.registration_and_confirmation
              pure (.ok (.released registration.processGroup registration.token
                evidence.1 evidence.2 receipt))
  | .tentative registration =>
      match fromRegistrar (← registration.abort) with
      | .ok () =>
          match ← registration.abortReceipt with
          | .error error => pure (.error (.registrar error))
          | .ok receipt => pure (.ok (.aborted registration.processGroup registration.token
              registration.registration_receipt receipt))
      | .error error => pure (.error error)
  | .registering _ processGroup =>
      pure (.error (Error.process "settle ambiguous guard registration"
        (s!"REGISTER for process group {processGroup} returned no token; " ++
        "generation containment must close its tentative guard custody")))

private def settlePumps
    (owner : LaunchCleanupOwner) :
    IO (Except Error (PumpEffects.Delivered .stdout × PumpEffects.Delivered .stderr)) := do
  match ← owner.resources.stdoutPump.get, ← owner.resources.stderrPump.get with
  | some stdoutPump, some stderrPump =>
      awaitPumpTasks stdoutPump stderrPump owner.resources.drainTimeoutMs
  | some _, none | none, some _ | none, none =>
      -- Partial construction provides no proof-bearing pump completion result.
      -- Retain the cleanup owner because safe settlement cannot be established.
      pure (.error (.process "settle retained launch pumps"
        "the launch failed before both proof-bearing pump tasks were published"))

/-- An uncertain registration cannot discharge locally retryable ownership. -/
private def preferRetry (result : Except Error α) (fallback : Error) : Error :=
  match result with
  | .error error => if error.cleanupRetryable then error else fallback
  | .ok _ => fallback

set_option backward.do.legacy true in
private def settleResources (owner : LaunchCleanupOwner) : IO (Except Error LaunchCompletion) := do
  let child ← owner.resources.settleChild
  let registration ← owner.settleRegistration
  let pumps ← owner.settlePumps
  let runtime ← owner.resources.releaseRuntimeAfterChild child
  owner.resources.target.atomically do set ContainmentEffects.Target.inactive
  match registration, child, pumps, runtime with
    | .error error, _, _, _ => pure (.error (preferRetry child (preferRetry pumps error)))
    | _, .error error, _, _ => pure (.error (preferRetry pumps error))
    | _, _, .error error, _ => pure (.error error)
    | .ok custody, .ok ⟨root, childClosed⟩, .ok (stdout, stderr), runtime =>
      match closed : runtime.value with
      | .error error => pure (.error error)
      | .ok () =>
        if root.pid != owner.resources.rootPid then
          return .error (.process "settle retained launch" "root identity mismatch")
        if stdout.log != owner.resources.stdoutLog || stderr.log != owner.resources.stderrLog then
          return .error (.process "settle retained launch" "pump log identity mismatch")
        if custodyRoot : custody.groupMatches root.pid = true then
          if stdoutRoot : stdout.rootPid = root.pid then
            if stderrRoot : stderr.rootPid = root.pid then
              pure (.ok (.mk root stdout stderr custody custodyRoot
                owner.resources.runtimeDirectory.descriptor owner.resources.runtimeDirectory.readyName
                ⟨childClosed⟩ stdoutRoot stderrRoot (runtime.closed closed)))
            else pure (.error (.process "settle retained launch" "stderr root identity mismatch"))
          else pure (.error (.process "settle retained launch" "stdout root identity mismatch"))
        else pure (.error (.process "settle retained launch" "guard root identity mismatch"))

def SettlesResources (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error LaunchCompletion)
    (after : world) : Prop := semantics.execute owner.settleResources before result after

def SettlesCustody (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error LaunchCustodyReceipt)
    (after : world) : Prop := semantics.execute owner.settleRegistration before result after

def ReadsLocalCustody (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  semantics.execute owner.resources.custody.get before RetainedLaunchCustody.local after

def ReadsGuardedCustody (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (registration : Registration) (before after : world) : Prop :=
  semantics.execute owner.resources.custody.get before (.guarded registration) after

def ReadsTentativeCustody (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (registration : TentativeRegistration) (before after : world) : Prop :=
  semantics.execute owner.resources.custody.get before (.tentative registration) after

def CustodyCell (owner : LaunchCleanupOwner)
    (property : (cell : Type) → IO.Ref cell → Prop) : Prop :=
  property RetainedLaunchCustody owner.resources.custody

def TerminatesRegistration (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (registration : Registration) (before : world)
    (result : Except Guard.Registration.Error Unit) (after : world) : Prop :=
  semantics.execute (registration.terminateObservingRootReady
    owner.resources.observeRootExit owner.resources.rootReaped) before result after

def RootCallbacksControl (owner : LaunchCleanupOwner)
    (property : IO Unit → IO Bool → Prop) : Prop :=
  property owner.resources.observeRootExit owner.resources.rootReaped

def SettlesPumps (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world)
    (result : Except Error (PumpEffects.Delivered .stdout × PumpEffects.Delivered .stderr))
    (after : world) : Prop := semantics.execute owner.settlePumps before result after

def ReleasesRuntime (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (result : Except Error Unit)
    (after : world) : Prop := ∃ receipt,
  semantics.execute owner.resources.runtimeDirectory.releaseChecked before receipt after ∧
    receipt.value = result

def RuntimeControl (owner : LaunchCleanupOwner)
    (property : (directory : Fd) → (readyName : String) → (Fd → IO (SysResult Unit)) →
      Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName) → Prop) : Prop :=
  property owner.resources.runtimeDirectory.descriptor owner.resources.runtimeDirectory.readyName
    owner.resources.runtimeDirectory.closeDescriptor owner.resources.runtimeDirectory.state

def InactivatesTarget (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  semantics.execute (owner.resources.target.atomically do set ContainmentEffects.Target.inactive)
    before () after

def TargetControl (owner : LaunchCleanupOwner)
    (property : (cell : Type) → Std.Mutex cell → cell → Prop) : Prop :=
  property TerminationTarget owner.resources.target .inactive

def WorkerCells (owner : LaunchCleanupOwner)
    (property : IO.Ref (Option (PumpEffects.Worker .stdout)) →
      IO.Ref (Option (PumpEffects.Worker .stderr)) → Prop) : Prop :=
  property owner.resources.stdoutPump owner.resources.stderrPump

def ReadsStdoutWorker (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (worker : PumpEffects.Worker .stdout)
    (after : world) : Prop :=
  semantics.execute owner.resources.stdoutPump.get before (some worker) after

def ReadsStderrWorker (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before : world) (worker : PumpEffects.Worker .stderr)
    (after : world) : Prop :=
  semantics.execute owner.resources.stderrPump.get before (some worker) after

set_option backward.do.legacy true in
/--
Join and settle the concrete authority returned by a post-spawn launch
failure. The original background containment task is joined first; subsequent
calls then retry only still-owned guard operations and cached/retry-safe pump
or runtime-directory operations. Success proves that no child/guard/log/runtime
capability remains live.
-/
private def closeBody (owner : LaunchCleanupOwner) :
    Std.AtomicT (Option LaunchCompletion) IO (Except Error LaunchCompletion) := do
  match ← get with
  | some completion => return .ok completion
  | none => pure ()
  owner.startContainment
  let task? ← (owner.resources.containmentTask.atomically get : IO _)
  let some task := task?
    | pure (.error (.process "join retained launch cleanup"
        "containment owner was not published"))
  match ← IO.wait task with
  | .error error =>
      pure (.error (.process "join retained launch cleanup" (toString error)))
  | .ok () =>
      match ← owner.settleResources with
      | .error error => pure (.error error)
      | .ok completion =>
          set (some completion)
          pure (.ok completion)

def ExecutesCloseBody
    (semantics : Process.Effect.MonadSemantics
      (Std.AtomicT (Option LaunchCompletion) IO) (world × Option LaunchCompletion))
    (owner : LaunchCleanupOwner) (before : world × Option LaunchCompletion)
    (result : Except Error LaunchCompletion) (after : world × Option LaunchCompletion) : Prop :=
  semantics.execute owner.closeBody before result after

def CompletionCell (owner : LaunchCleanupOwner)
    (property : Std.Mutex (Option LaunchCompletion) → Prop) : Prop :=
  property owner.resources.completion

def CloseControl (owner : LaunchCleanupOwner)
    (property : Std.AtomicT (Option LaunchCompletion) IO (Except Error LaunchCompletion) → Prop) : Prop :=
  property owner.closeBody

def closeChecked (owner : LaunchCleanupOwner) : IO (Except Error LaunchCompletion) :=
  owner.resources.completion.atomically owner.closeBody

/-- Concurrent callers serialize settlement and replay the same checked result. -/
def close (owner : LaunchCleanupOwner) : IO (Except Error Unit) := do
  pure ((← owner.closeChecked).map fun _ => ())

end LaunchCleanupOwner

/--
Completed native-control evidence. OS meanings of the individual observations
are separate from this library-side conjunction; no timeout is a receipt.
-/
structure Completion where
  private mk ::
  result : Result
  processGroup : ProcessGroupId
  token : ProcessGuard.RegistrationToken
  stdoutLog : Fd
  stderrLog : Fd
  directory : Fd
  readyName : String
  evidence : ∃ (root : RootEffects.Observation)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr),
    root.pid = processGroup.value ∧ root.exitCode = result.exitCode ∧
    stdout.count = result.stdoutBytes ∧ stderr.count = result.stderrBytes ∧
    stdout.rootPid = root.pid ∧ stderr.rootPid = root.pid ∧
    stdout.log = stdoutLog ∧ stderr.log = stderrLog ∧
    Nonempty (StdinEffects.Receipt root.pid) ∧
    Nonempty (Guard.Registration.ReleaseEffects.Released token) ∧
    ∃ trace, Process.Effect.Executes
      (RuntimeDirectoryEffects.program directory readyName) trace (.ok ())

/-- Every public checked completion contains each independent retirement receipt. -/
theorem Completion.retirement_receipts (completion : Completion) :
    ∃ (root : RootEffects.Observation)
      (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr),
      root.pid = completion.processGroup.value ∧
      root.exitCode = completion.result.exitCode ∧
      stdout.count = completion.result.stdoutBytes ∧
      stderr.count = completion.result.stderrBytes ∧
      stdout.rootPid = root.pid ∧ stderr.rootPid = root.pid ∧
      stdout.log = completion.stdoutLog ∧ stderr.log = completion.stderrLog ∧
      Nonempty (StdinEffects.Receipt root.pid) ∧
      Nonempty (Guard.Registration.ReleaseEffects.Released completion.token) ∧
      ∃ trace, Process.Effect.Executes
        (RuntimeDirectoryEffects.program completion.directory completion.readyName)
        trace (.ok ()) := completion.evidence

inductive OperationState where
  /-- A child wait handle still exists. -/
  | live
  /--
  The root exit code has been retained after consuming the wait observation.
  Cleanup may be resumed without a second wait or a forged exit observation;
  a failed stdin half-close may still retain its exact Handle separately.
  -/
  | exited (exitCode : RootEffects.Observation) (retainedFailure : Option Error)
  /-- A permanent cleanup outcome is stable and replayable. -/
  | terminal (result : Except Error Completion)

structure Handle where
  private mk ::
  private child : Std.Mutex (Option ActiveChild)
  private childRelease : Std.Mutex (Option ChildRelease)
  private rootExitObserved : Std.Mutex (Option RootEffects.Observation)
  private registration : Registration
  private stdoutLog : Fd
  private stderrLog : Fd
  private stdoutPump : PumpTask .stdout
  private stderrPump : PumpTask .stderr
  private runtimeDirectory : RuntimeDirectoryOwner
  private closeStdinHandle : IO.FS.Handle → IO (SysResult Unit)
  private drainTimeoutMs : Nat
  private supervisor : Std.Mutex State
  private operation : Std.Mutex OperationState
  private stdinLock : Std.Mutex Unit

namespace Handle

def snapshot (handle : Handle) : IO State :=
  handle.supervisor.atomically get

private def child? (handle : Handle) : IO (Option ActiveChild) :=
  handle.child.atomically get

private def tryChild? (handle : Handle) : IO (Option (Option ActiveChild)) :=
  handle.child.tryAtomically get

private def waitRoot (handle : Handle) : IO (Except Error RootEffects.Observation) :=
  handle.rootExitObserved.atomically (RootEffects.waitCached (sampleChildExit handle.child))

/-- Settlement only reads a published observation. It must never wait on a live child. -/
private def cachedRoot (handle : Handle) : IO (Except Error RootEffects.Observation) := do
  match ← handle.rootExitObserved.atomically get with
  | some root => pure (.ok root)
  | none => pure (.error (.process "settle child" "missing root exit observation"))

private def pollRoot (handle : Handle) : IO (Except IO.Error (Option RootEffects.Observation)) :=
  RootEffects.tryPollCached handle.rootExitObserved (sampleChildPoll handle.child)

def WaitsRoot (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (observation : RootEffects.Observation) (after : world) : Prop :=
  semantics.execute handle.waitRoot before (.ok observation) after

def ReadsCachedRoot (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (observation : RootEffects.Observation) (after : world) : Prop :=
  semantics.execute handle.cachedRoot before (.ok observation) after

def PollsRoot (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (observation : RootEffects.Observation) (after : world) : Prop :=
  semantics.execute handle.pollRoot before (.ok (some observation)) after

def ReadsChild (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (child : StdinEffects.ChildState) (after : world) : Prop :=
  semantics.execute handle.child? before (some child) after

def TryReadsChild (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (child : StdinEffects.ChildState) (after : world) : Prop :=
  semantics.execute handle.tryChild? before (some (some child)) after

def OperationCell (handle : Handle) (property : Std.Mutex OperationState → Prop) : Prop :=
  property handle.operation

def RootCell (handle : Handle) (property : Std.Mutex (Option RootEffects.Observation) → Prop) : Prop :=
  property handle.rootExitObserved

def SupervisorCell (handle : Handle) (property : Std.Mutex Model.Managed.State → Prop) : Prop :=
  property handle.supervisor

def ChildCell (handle : Handle) (property : Std.Mutex (Option StdinEffects.ChildState) → Prop) : Prop :=
  property handle.child

/-- Write raw bytes to the managed command's still-piped stdin. -/
def writeStdin (handle : Handle) (bytes : ByteArray) (flush : Bool := true) :
    IO (Except Error Unit) :=
  handle.stdinLock.atomically do
    -- The stdin lock excludes half-close and retirement throughout the
    -- blocking write. Root observation only needs the short child snapshot.
    match ← handle.child? with
    | none => pure (.error (.process "write stdin" "managed process is already complete"))
    | some (.stdinClosePending _ _ _) =>
        pure (.error (.process "write stdin" "managed process stdin close is pending"))
    | some (.stdinClosed _ _) =>
        pure (.error (.process "write stdin" "managed process stdin is closed"))
    | some (.piped child) =>
        try
          child.stdin.write bytes
          if flush then child.stdin.flush
          pure (.ok ())
        catch error => pure (.error (.process "write stdin" (toString error)))

private def flushInput (handle : Handle) : IO (Except Error Unit) := do
  try
    match ← handle.child? with
    | some (.piped child) => child.stdin.flush
    | some (.stdinClosePending _ stdin _) => stdin.flush
    | _ => pure ()
    pure (.ok ())
  catch error => pure (.error (.process "close stdin" (toString error)))

private def closeInput (handle : Handle) : IO (Except Error Unit) := do
  -- Flush outside the child cell. Still retire the endpoint if the reader
  -- disappeared, preserving the first failure for the caller.
  let flushed ← handle.flushInput
  let closed ← handle.child.atomically do
    try StdinEffects.closeInput handle.childRelease handle.closeStdinHandle "close stdin"
    catch error => pure (.error (.process "close stdin" (toString error)))
  pure (flushed *> closed)

/--
Flush buffered input and half-close the managed command's stdin while retaining
stdout/stderr and child custody. Repeated closes are idempotent. Later writes
are rejected.
-/
def closeStdin (handle : Handle) : IO (Except Error Unit) :=
  handle.stdinLock.atomically (liftM handle.closeInput)

/--
Discharge post-wait child-handle ownership explicitly.  In particular, a
caller need not have half-closed stdin before natural exit.  A failed native
half-close retains the exact Handle in `stdinClosePending`, because failure may
have preceded descriptor replacement. A bare fd number cannot safely be retried.
-/
private def releaseExitedChildHandles (handle : Handle) : IO (Except Error ChildRelease) := do
  -- A failed KILL can leave the reader alive. Never wait for a writer
  -- while holding the settlement lock needed for another termination.
  let result ← handle.stdinLock.tryAtomically (liftM (StdinEffects.releaseChecked
    handle.child handle.childRelease handle.closeStdinHandle "close exited child stdin"))
  pure (result.getD (.error (.process "close exited child stdin" "stdin is busy")))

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
    (handle : Handle) : IO (Except Error
      (Guard.Registration.ReleaseEffects.Released handle.registration.token ×
        PumpEffects.Delivered .stdout × PumpEffects.Delivered .stderr)) := do
  match ← handle.ensureRootExitObserved with
  | .error error => pure (.error error)
  | .ok () =>
      match ← handle.ensureGroupAbsence with
      | .error error => pure (.error error)
      | .ok () =>
          match ← handle.ensureRegistrationClosed with
          | .error error => pure (.error error)
          | .ok () =>
              match ← handle.registration.releaseReceipt with
              | .error error => pure (.error (.registrar error))
              | .ok released =>
                  pure ((← awaitPumpTasks handle.stdoutPump handle.stderrPump
                    handle.drainTimeoutMs).map fun pumps => (released, pumps))

private inductive FinishOutcome where
  /-- Registration, pumps or stdin still need cleanup on this Handle. -/
  | retry (error : Error) (retainedFailure : Option Error)
  /-- All safe cleanup is exhausted and this exact outcome is stable. -/
  | terminal (result : Except Error Completion)

private def permanentFinishFailure
    (handle : Handle) (error : Error) : IO FinishOutcome := do
  markUncertain handle.supervisor
  pure (.terminal (.error error))

private def finishBody (handle : Handle) (retainedFailure : Option Error) :
    IO (Except Error (Guard.Registration.ReleaseEffects.Released handle.registration.token ×
      PumpEffects.Delivered .stdout × PumpEffects.Delivered .stderr)) :=
  match retainedFailure with
  | some error => pure (.error error)
  | none => do
    try handle.finishCustodyAndPumps
    catch error => pure (.error (.process "finish managed process" (toString error)))

private def ensurePumpsDrained (handle : Handle) : IO (Except Error Unit) := do
  let state ← handle.snapshot
  if state.phase == .closed then pure (.ok ())
  else advanceState handle.supervisor .pumpsDrained

/--
Failed custody still leaves two independent workers owning the log descriptors.
A timeout keeps the original failure and the exact workers for another join.
-/
private def drainAfterFailure (handle : Handle) (error : Error) : IO FinishOutcome := do
  markUncertain handle.supervisor
  let drained ← awaitPumpTasks handle.stdoutPump handle.stderrPump handle.drainTimeoutMs
  match drained with
  | .error (.pumpDrainTimedOut timeout) => pure (.retry (.pumpDrainTimedOut timeout) (some error))
  | _ => pure (.terminal (.error error))

/--
The directory owner caches its one-shot outcome independently. Report a retryable
error until stdin and both workers have retired. A retained permanent failure
prevents replaying an ambiguous registration exchange.
-/
private def finishAfterExit
    (handle : Handle) (exitCode : RootEffects.Observation)
    (retainedFailure : Option Error) : IO FinishOutcome := do
  let body ← handle.finishBody retainedFailure
  let runtimeReceipt ← handle.runtimeDirectory.releaseChecked
  let runtimeReleased := runtimeReceipt.value
  let childReleased ← handle.releaseExitedChildHandles
  let bodyFailure := match body with
    | .error error => if error.cleanupRetryable then none else some error
    | .ok _ => none
  match childReleased with
  | .error childError =>
      match bodyFailure with
      | some error =>
          markUncertain handle.supervisor
          pure (.retry childError (some error))
      | none => pure (.retry childError none)
  | .ok childReceipt =>
    match bodyFailure with
    | some error => handle.drainAfterFailure error
    | none =>
      match body, releasedRuntime : runtimeReleased with
      | .error error, _ => pure (.retry error none)
      | .ok _, .error error => handle.permanentFinishFailure error
      | .ok (released, stdoutBytes, stderrBytes), .ok () =>
          if pumpMatches : stdoutBytes.rootPid = exitCode.pid ∧ stderrBytes.rootPid = exitCode.pid ∧
              stdoutBytes.log = handle.stdoutLog ∧ stderrBytes.log = handle.stderrLog then
          if rootMatches : exitCode.pid = handle.registration.processGroup.value then
            if childMatches : childReceipt.1 = exitCode.pid then
              let advanced ← handle.ensurePumpsDrained
              match advanced with
              | .error error => handle.permanentFinishFailure error
              | .ok () =>
                  pure (.terminal (.ok (.mk {
                      exitCode := exitCode.exitCode
                      stdoutBytes := stdoutBytes.count
                      stderrBytes := stderrBytes.count
                    } handle.registration.processGroup handle.registration.token
                    handle.stdoutLog handle.stderrLog
                    handle.runtimeDirectory.descriptor handle.runtimeDirectory.readyName (by
                      refine ⟨exitCode, stdoutBytes, stderrBytes, rootMatches, rfl, rfl, rfl,
                        pumpMatches.1, pumpMatches.2.1, pumpMatches.2.2.1, pumpMatches.2.2.2,
                        ⟨childMatches ▸ childReceipt.2⟩, ⟨released⟩, ?_⟩
                      exact runtimeReceipt.closed releasedRuntime))))
            else handle.permanentFinishFailure (.process "finish managed process"
              "stdin retirement has a different root identity")
          else handle.permanentFinishFailure (.process "finish managed process"
            "root exit has a different guard identity")
          else handle.permanentFinishFailure (.process "finish managed process"
            "pump retirement has a different root or log identity")

private def replayTerminal
    (action : String) (result : Except Error Completion) : Except Error Completion :=
  match result with
  | .error error => .error error
  | .ok _ => .error (.process action "managed process was already completed")

private def finishAndPublish (handle : Handle) (root : RootEffects.Observation)
    (retainedFailure : Option Error) : Std.AtomicT OperationState IO (Except Error Completion) := do
  match ← handle.finishAfterExit root retainedFailure with
  | .retry error retained =>
      set (OperationState.exited root retained)
      pure (.error error)
  | .terminal result =>
      set (OperationState.terminal result)
      pure result

def FinishesAndPublishes
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT OperationState IO) (world × OperationState))
    (handle : Handle) (root : RootEffects.Observation) (retainedFailure : Option Error)
    (before : world × OperationState) (result : Except Error Completion)
    (after : world × OperationState) : Prop :=
  semantics.execute (handle.finishAndPublish root retainedFailure) before result after

def Finishes (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (root : RootEffects.Observation) (retainedFailure : Option Error)
    (before : world) (completion : Completion) (after : world) : Prop :=
  semantics.execute (handle.finishAfterExit root retainedFailure)
    before (.terminal (.ok completion)) after

def DrainsSupervisor (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before after : world) : Prop :=
  semantics.execute handle.ensurePumpsDrained before (.ok ()) after

def SettlesCustodyAndPumps (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (after : world) : Prop := ∃ released,
  semantics.execute handle.finishCustodyAndPumps before (.ok (released, stdout, stderr)) after

def ReadsReleaseReceipt (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before after : world) : Prop := ∃ receipt,
  semantics.execute handle.registration.releaseReceipt before (.ok receipt) after

def RegistrationControl (handle : Handle)
    (property : Guard.Registration.Registration → Prop) : Prop :=
  property handle.registration

def PumpWorkers (handle : Handle)
    (property : PumpEffects.Worker .stdout → PumpEffects.Worker .stderr → Prop) : Prop :=
  property handle.stdoutPump handle.stderrPump

def ReleasesRuntime (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (result : Except Error Unit)
    (after : world) : Prop := ∃ receipt,
  semantics.execute handle.runtimeDirectory.releaseChecked before receipt after ∧ receipt.value = result

def RuntimeControl (handle : Handle)
    (property : (directory : Fd) → (readyName : String) → (Fd → IO (SysResult Unit)) →
      Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName) → Prop) : Prop :=
  property handle.runtimeDirectory.descriptor handle.runtimeDirectory.readyName
    handle.runtimeDirectory.closeDescriptor handle.runtimeDirectory.state

def ReleasesChild (semantics : Process.Effect.MonadSemantics IO world)
    (handle : Handle) (before : world) (result : Except Error StdinEffects.Release)
    (after : world) : Prop := semantics.execute handle.releaseExitedChildHandles before result after

def ChildReleaseControl (handle : Handle)
    (property : Std.Mutex (Option StdinEffects.ChildState) → Std.Mutex (Option StdinEffects.Release) →
      (IO.FS.Handle → IO (SysResult Unit)) → String → Prop) : Prop :=
  property handle.child handle.childRelease handle.closeStdinHandle "close exited child stdin"

/--
Poll and retain the direct child's exit exactly once.  This callback is total
and nonblocking so the guarded registrar can invoke it immediately before each
atomic `RELEASE` liveness probe without weakening its bounded termination proof.
-/
private def observeRootExit
    (children : Std.Mutex (Option ActiveChild))
    (shared : Std.Mutex (Option RootEffects.Observation))
    (observation : IO.Ref (Option (Except IO.Error RootEffects.Observation))) : IO Unit := do
  if (← observation.get).isSome then pure ()
  else
    let attempted ← RootEffects.tryPollCached shared (sampleChildPoll children)
    match attempted with
    | .error error => observation.set (some (.error error))
    | .ok none => pure ()
    | .ok (some exitCode) => observation.set (some (.ok exitCode))

/--
Await natural exit, then KILL descendants, prove absence, unregister, and
drain both pumps.  `pumpDrainTimedOut` retains the observed exit and remains
retryable on this same handle; a caller must not release external admission
until a later call succeeds or a permanent error is contained.
-/
private def awaitBody (handle : Handle) (observed : RootEffects.Observation) :
    Std.AtomicT OperationState IO (Except Error Completion) := do
    match ← get with
    | .terminal result => pure (replayTerminal "await" result)
    | .exited exitCode retainedFailure =>
        if exitCode = observed then handle.finishAndPublish exitCode retainedFailure
        else pure (.error (.process "await" "retained root exit changed"))
    | .live =>
      -- Only descendant cleanup may unblock an in-flight stdin write.
      match ← handle.cachedRoot with
      | .error error =>
          markUncertain handle.supervisor
          pure (.error error)
      | .ok exitCode =>
          if exitCode = observed then
            set (OperationState.exited exitCode none)
            handle.finishAndPublish exitCode none
          else pure (.error (.process "await" "cached root exit changed"))

def ExecutesAwaitBody
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT OperationState IO) (world × OperationState))
    (handle : Handle) (observed : RootEffects.Observation) (before : world × OperationState)
    (result : Except Error Completion) (after : world × OperationState) : Prop :=
  semantics.execute (handle.awaitBody observed) before result after

/--
A failed waiter may be overtaken before it can report the error. Only an
empty, uncontended cache still warrants marking a live operation uncertain.
Never wait on another observer while holding the settlement lock.
-/
private def noteWaitFailure (handle : Handle) (error : Error) : IO Error :=
  handle.operation.atomically do
    let pending := Error.process "await" "cleanup is pending"
    match ← get with
    | .terminal (.error terminal) => pure terminal
    | .terminal (.ok _) => pure (.process "await" "managed process was already completed")
    | .exited .. => pure pending
    | .live =>
      let reported ← handle.rootExitObserved.tryAtomically do
        if (← get).isSome then pure pending
        else
          markUncertain handle.supervisor
          pure error
      pure (reported.getD pending)

/--
Wait under the shared root cache alone so termination can send TERM and KILL.
Recheck operation state under the settlement lock in case another caller
finished or retained cleanup while we waited.
-/
def awaitChecked (handle : Handle) : IO (Except Error Completion) := do
  match ← handle.waitRoot with
  | .error error => pure (.error (← handle.noteWaitFailure error))
  | .ok root => handle.operation.atomically (handle.awaitBody root)

/--
Observe natural exit without blocking.  A positive observation consumes the
child handles and runs the same custody/absence/pump proof path as `await`.
After `pumpDrainTimedOut`, later calls resume from the retained exit code.
-/
private def tryAwaitBody (handle : Handle) :
    Std.AtomicT OperationState IO (Except Error (Option Completion)) := do
    match ← get with
    | .terminal result =>
        pure ((replayTerminal "try await" result).map some)
    | .exited exitCode retainedFailure =>
        pure ((← handle.finishAndPublish exitCode retainedFailure).map some)
    | .live =>
      -- pollRoot only needs the child mutex on a cache miss.
      match ← handle.pollRoot with
      | .error error =>
          markUncertain handle.supervisor
          pure (.error (.process "poll child" (toString error)))
      | .ok none => pure (.ok none)
      | .ok (some exitCode) =>
          set (OperationState.exited exitCode none)
          pure ((← handle.finishAndPublish exitCode none).map some)

def ExecutesTryAwaitBody
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT OperationState IO) (world × OperationState))
    (handle : Handle) (before : world × OperationState) (result : Except Error (Option Completion))
    (after : world × OperationState) : Prop := semantics.execute handle.tryAwaitBody before result after

def tryAwaitChecked (handle : Handle) : IO (Except Error (Option Completion)) :=
  handle.operation.atomically handle.tryAwaitBody

/-- Once the root has been reaped, a failed RELEASE cannot strand local owners. -/
private def retainTerminationFailure (handle : Handle)
    (observed : Option (Except IO.Error RootEffects.Observation)) (error : Error) :
    Std.AtomicT OperationState IO (Except Error Completion) := do
  match observed with
  | some (.ok root) =>
      if error.cleanupRetryable then
        set (OperationState.exited root none)
        pure (.error error)
      else
        set (OperationState.exited root (some error))
        handle.finishAndPublish root (some error)
  | some (.error _) =>
      markUncertain handle.supervisor
      pure (.error error)
  | none =>
      if error.cleanupRetryable then pure (.error error)
      else
        markUncertain handle.supervisor
        pure (.error error)

private def selectTerminationRoot (handle : Handle)
    (observed : Option (Except IO.Error RootEffects.Observation)) : IO (Except Error RootEffects.Observation) := do
  match observed with
  | some (.ok exitCode) => pure (.ok exitCode)
  | some (.error error) => pure (.error (.process "poll terminated child" (toString error)))
  | none => handle.cachedRoot

/--
Skip TERM when a waiter or pump has already reaped the root. Settlement will
read that receipt and clean up descendants. A busy cache may belong to a
blocking waiter, so termination must remain free to signal in that case.
-/
private def terminateIfLive (handle : Handle)
    (rootExit : IO.Ref (Option (Except IO.Error RootEffects.Observation))) :
    IO (Except Guard.Registration.Error Unit) := do
  if ← RootEffects.cachedPermission handle.rootExitObserved then return .ok ()
  let observe := observeRootExit handle.child handle.rootExitObserved rootExit
  let stopped ← handle.registration.terminateObservingRootReady observe
    (do pure (RootEffects.permitsRelease (← rootExit.get)))
  -- Another observer can publish while we wait for custody, even if the
  -- initial SIGNAL fails before the registrar calls its first probe.
  if let .error _ := stopped then observe
  pure stopped

private def terminateBody (handle : Handle) : Std.AtomicT OperationState IO (Except Error Completion) := do
    match ← get with
    | .terminal result => pure (replayTerminal "terminate" result)
    | .exited exitCode retainedFailure =>
        handle.finishAndPublish exitCode retainedFailure
    | .live =>
      let rootExit ← IO.mkRef (none : Option (Except IO.Error RootEffects.Observation))
      let stopped := fromRegistrar (← handle.terminateIfLive rootExit)
      let observed ← (rootExit.get : IO (Option (Except IO.Error RootEffects.Observation)))
      match stopped with
      | .error error => handle.retainTerminationFailure observed error
      | .ok () =>
          let exitResult ← handle.selectTerminationRoot observed
          match exitResult with
          | .error error =>
              markUncertain handle.supervisor
              pure (.error error)
          | .ok exitCode =>
              set (OperationState.exited exitCode none)
              handle.finishAndPublish exitCode none

def ExecutesTerminateBody
    (semantics : Process.Effect.MonadSemantics (Std.AtomicT OperationState IO) (world × OperationState))
    (handle : Handle) (before : world × OperationState) (result : Except Error Completion)
    (after : world × OperationState) : Prop := semantics.execute handle.terminateBody before result after

/-- Terminate the guarded group and settle the retained child and local resources. -/
def terminateChecked (handle : Handle) : IO (Except Error Completion) :=
  handle.operation.atomically handle.terminateBody

/-- Await completion and project the caller-facing result from its checked receipts. -/
def await (handle : Handle) : IO (Except Error Result) := do
  pure ((← handle.awaitChecked).map Completion.result)

/-- Nonblocking root observation, followed by checked settlement when it has exited. -/
def tryAwait (handle : Handle) : IO (Except Error (Option Result)) := do
  pure ((← handle.tryAwaitChecked).map (Option.map Completion.result))

/-- Bounded guard termination followed by checked settlement. -/
def terminate (handle : Handle) : IO (Except Error Result) := do
  pure ((← handle.terminateChecked).map Completion.result)

end Handle

namespace GateEffects

open Process.Effect

inductive Operation : Type → Type where
  | retainRegistering (group : ProcessGroupId) : Operation Unit
  | prepare (group : ProcessGroupId) : Operation (Except Guard.Registration.Error TentativeRegistration)
  | retainTentative (registration : TentativeRegistration) : Operation Unit
  | getpgid (pid : UInt32) : Operation (SysResult Pgid)
  | abort (registration : TentativeRegistration) : Operation (Except Guard.Registration.Error Unit)
  | forgetCustody : Operation Unit
  | confirm (registration : TentativeRegistration) : Operation (Except Guard.Registration.Error Registration)
  | retainGuarded (registration : Registration) : Operation Unit
  | advance (command : Model.Managed.Command) : Operation (Except Error Unit)
  | writeGate (registration : Registration) : Operation (Except Error Unit)
  | markUncertain : Operation Unit
  | removeReady : Operation (Except Error Unit)

def fail (error : Error) : Program Operation (Except Error Registration) :=
  .call .markUncertain fun _ => .done (.error error)

def afterWrite (registration : Registration) (written : Except Error Unit) :
    Program Operation (Except Error Registration) :=
        match written with
        | .error error => fail error
        | .ok () => .call (.advance .gateWriteAcknowledged) fun advanced =>
            match advanced with
            | .error error => fail error
            | .ok () => .call .removeReady fun removed =>
                match removed with
                | .error error => fail error
                | .ok () => .done (.ok registration)

def gate (registration : Registration) : Program Operation (Except Error Registration) :=
  .call (.advance .registerAcknowledged) fun advanced =>
    match advanced with
    | .error error => fail error
    | .ok () => .call (.writeGate registration) (afterWrite registration)

def Operation.Writes : {α : Type} → Operation α → Prop
  | _, .writeGate _ => True
  | _, _ => False

private theorem fail_noWrite (error : Error) :
    (fail error).All (fun operation => ¬ Operation.Writes operation) := by
  simp [fail, Program.All, Operation.Writes]

private theorem afterWrite_noWrite (registration : Registration) (written : Except Error Unit) :
    (afterWrite registration written).All (fun operation => ¬ Operation.Writes operation) := by
  cases written with
  | error error => exact fail_noWrite _
  | ok value =>
    cases value
    refine ⟨by simp [Operation.Writes], ?_⟩
    intro advanced
    cases advanced with
    | error error => exact fail_noWrite _
    | ok value =>
      cases value
      refine ⟨by simp [Operation.Writes], ?_⟩
      intro removed
      cases removed with
      | error error => exact fail_noWrite _
      | ok value => trivial

private theorem gate_write_prefix (registration : Registration)
    (trace : List (Event Operation))
    (invocation : InvokesWhere Operation.Writes (gate registration) trace) :
    trace = [⟨_, .advance .registerAcknowledged, .ok ()⟩] := by
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail advanced
    cases advanced with
    | error error => exact False.elim (Program.not_invokesWhere _ _ (fail_noWrite _) _ invocation)
    | ok value =>
      cases value
      cases invocation with
      | here _ => rfl
      | step invocation =>
        exact False.elim (Program.not_invokesWhere _ _ (afterWrite_noWrite _ _) _ invocation)

def abortInvalid (tentative : TentativeRegistration) :
    Program Operation (Except Error Registration) :=
  .call (.abort tentative) fun aborted =>
    match aborted with
    | .ok () => .call .forgetCustody fun _ =>
        .done (.error (.process "confirm child-host registration"
          "child ceased to be its process-group leader after REGISTER"))
    | .error error => fail (.registrar error)

def confirmAndGate (tentative : TentativeRegistration) :
    Program Operation (Except Error Registration) :=
  .call (.confirm tentative) fun confirmed =>
    match confirmed with
    | .error error => fail (.registrar error)
    | .ok registration => .call (.retainGuarded registration) fun _ => gate registration

/-- Finite production launch control; readiness is supplied by the checked read loop. -/
def registrationProgram (directory : Fd) (name : String) (pid : UInt32)
    (_ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId) :
    Program Operation (Except Error Registration) :=
  .call (.retainRegistering group) fun _ =>
    .call (.prepare group) fun prepared =>
      match prepared with
      | .error error =>
          if definitiveRegisterRejection group error then
            .call .forgetCustody fun _ => .done (.error (.registrar error))
          else fail (.registrar error)
      | .ok tentative => .call (.retainTentative tentative) fun _ =>
          .call (.getpgid pid) fun identity =>
            match identity with
            | .error _ => abortInvalid tentative
            | .ok actual =>
                if actual != pid then abortInvalid tentative else confirmAndGate tentative

/-- The numeric registration request must designate the authenticated child itself. -/
def program (directory : Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId) :
    Program Operation (Except Error Registration) :=
  if group.value != pid then
    .done (.error (.process "register child-host" "registration identity differs from child PID"))
  else registrationProgram directory name pid ready group

/-- Ordered observations authorizing the actual one-byte workload-gate invocation. -/
def AuthorizedPrefix (group : ProcessGroupId) (pid : UInt32)
    (trace : List (Event Operation)) : Prop :=
  ∃ tentative registration,
    trace = [⟨_, .retainRegistering group, ()⟩, ⟨_, .prepare group, .ok tentative⟩,
      ⟨_, .retainTentative tentative, ()⟩, ⟨_, .getpgid pid, .ok pid⟩,
      ⟨_, .confirm tentative, .ok registration⟩, ⟨_, .retainGuarded registration, ()⟩,
      ⟨_, .advance .registerAcknowledged, .ok ()⟩]

private theorem forget_noWrite (error : Error) :
    (Program.call Operation.forgetCustody (fun _ => .done (.error error)) :
      Program Operation (Except Error Registration)).All
      (fun operation => ¬ Operation.Writes operation) := by
  simp [Program.All, Operation.Writes]

private theorem abortInvalid_noWrite (tentative : TentativeRegistration) :
    (abortInvalid tentative).All (fun operation => ¬ Operation.Writes operation) := by
  refine ⟨by simp [Operation.Writes], ?_⟩
  intro aborted
  cases aborted with
  | error error => exact fail_noWrite _
  | ok value => cases value; exact forget_noWrite _

/-- Every gate attempt follows checked readiness, identity revalidation, and retained confirmation. -/
private theorem registration_gate_invocation_authorized
    (directory : Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (trace : List (Event Operation))
    (invocation : InvokesWhere Operation.Writes (registrationProgram directory name pid ready group) trace) :
    (∃ observed, Executes (ReadyEffects.program directory name pid) observed (.ok true)) ∧
      AuthorizedPrefix group pid trace := by
  refine ⟨ready.property, ?_⟩
  unfold registrationProgram at invocation
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    rename_i tail retained
    cases retained
    cases invocation with
    | here impossible => cases impossible
    | step invocation =>
      rename_i tail prepared
      cases prepared with
      | error error =>
        dsimp only at invocation
        split at invocation
        · exact False.elim (Program.not_invokesWhere _ _ (forget_noWrite _) _ invocation)
        · exact False.elim (Program.not_invokesWhere _ _ (fail_noWrite _) _ invocation)
      | ok tentative =>
        cases invocation with
        | here impossible => cases impossible
        | step invocation =>
          rename_i tail retained
          cases retained
          cases invocation with
          | here impossible => cases impossible
          | step invocation =>
            rename_i tail identity
            cases identity with
            | error error =>
              exact False.elim (Program.not_invokesWhere _ _ (abortInvalid_noWrite _) _ invocation)
            | ok actual =>
              dsimp only at invocation
              split at invocation
              · exact False.elim (Program.not_invokesWhere _ _ (abortInvalid_noWrite _) _ invocation)
              · rename_i same
                have same : actual = pid := by simpa using same
                subst actual
                cases invocation with
                | here impossible => cases impossible
                | step invocation =>
                  rename_i tail confirmed
                  cases confirmed with
                  | error error => exact False.elim (Program.not_invokesWhere _ _ (fail_noWrite _) _ invocation)
                  | ok registration =>
                    cases invocation with
                    | here impossible => cases impossible
                    | step invocation =>
                      rename_i tail retained
                      cases retained
                      have gatePrefix := gate_write_prefix _ _ invocation
                      subst tail
                      exact ⟨tentative, registration, rfl⟩

theorem gate_invocation_authorized
    (directory : Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (trace : List (Event Operation))
    (invocation : InvokesWhere Operation.Writes (program directory name pid ready group) trace) :
    group.value = pid ∧
      (∃ observed, Executes (ReadyEffects.program directory name pid) observed (.ok true)) ∧
      AuthorizedPrefix group pid trace := by
  unfold program at invocation
  split at invocation
  · cases invocation
  · rename_i same
    exact ⟨by simpa using same,
      registration_gate_invocation_authorized _ _ _ _ _ _ invocation⟩

private def deliver (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (registration : Registration) : IO Unit := do
  owner.resources.target.atomically do
    set (ContainmentEffects.Target.guarded registration owner.resources.observeRootExit owner.resources.rootReaped)
  child.stdin.write (ByteArray.empty.push childHostGateByte)
  child.stdin.flush

def DeliveryAction (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (registration : Registration) (property : IO Unit → Prop) : Prop :=
  property (deliver child owner registration)

private def invoke (registrar : Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (readyName : String) :
    {α : Type} → Operation α → IO α
  | _, .retainRegistering group => owner.resources.custody.set (.registering registrar group)
  | _, .prepare group => registrar.prepare group
  | _, .retainTentative tentative => owner.resources.custody.set (.tentative tentative)
  | _, .getpgid pid => Posix.getpgid pid
  | _, .abort tentative => tentative.abort
  | _, .forgetCustody => owner.resources.custody.set .local
  | _, .confirm tentative => tentative.confirm
  | _, .retainGuarded registration => owner.resources.custody.set (.guarded registration)
  | _, .advance command => advanceState owner.resources.supervisor command
  | _, .writeGate registration => do
      try
        match ← registration.withConfirmedCustody
            (deliver child owner registration) with
        | .ok () => pure (.ok ())
        | .error error => pure (.error (.registrar error))
      catch error => pure (.error (.process "release child-host gate" (toString error)))
  | _, .markUncertain => Process.Managed.markUncertain owner.resources.supervisor
  | _, .removeReady =>
      Process.Managed.removeReady owner.resources.runtimeDirectory.descriptor readyName

def Runs (semantics : Process.Effect.MonadSemantics IO world)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (directory : Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (before : world) (registration : Registration) (after : world) : Prop := ∃ checked,
  semantics.execute ((program directory name child.pid ready group).interpret (invoke registrar child owner name))
    before checked after ∧ checked.val = .ok registration

def Invoked (semantics : Process.Effect.MonadSemantics IO world)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    {α : Type} (operation : Operation α) (before : world) (result : α) (after : world) : Prop :=
  semantics.execute (invoke registrar child owner name operation) before result after

def Progresses (semantics : Process.Effect.MonadSemantics IO world)
    (partialIO : Process.Effect.PrefixSemantics IO semantics)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (directory : Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (before after : world) : Prop :=
  partialIO.progress ((program directory name child.pid ready group).interpret (invoke registrar child owner name))
    before after

def OperationProgresses (semantics : Process.Effect.MonadSemantics IO world)
    (partialIO : Process.Effect.PrefixSemantics IO semantics)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    {α : Type} (operation : Operation α) (before after : world) : Prop :=
  partialIO.progress (invoke registrar child owner name operation) before after

end GateEffects

private def completePostSpawnLaunch
    (launcher : Launcher) (spec : ValidatedSpec)
    (child : IO.Process.Child PipedConfig) (readyName : String)
    (owner : LaunchCleanupOwner) (stdoutPump : PumpTask .stdout) (stderrPump : PumpTask .stderr) :
    IO (Except Error Handle) := do
  let supervisor := owner.resources.supervisor
  let runtimeOwner := owner.resources.runtimeDirectory
  match ← advanceState supervisor .childSpawned with
  | .error error =>
      markUncertain supervisor
      pure (.error error)
  | .ok () =>
      match ← awaitReady child runtimeOwner.descriptor readyName stdoutPump stderrPump
          owner.resources.rootExitObserved spec.startupTimeoutMs with
      | .error error =>
          markUncertain supervisor
          pure (.error error)
      | .ok readiness =>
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
              let completed ← (GateEffects.program runtimeOwner.descriptor readyName
                child.pid readiness processGroup).interpret
                  (GateEffects.invoke registrar child owner readyName)
              match completed.val with
              | .error error => pure (.error error)
              | .ok registration =>
                  pure (.ok (.mk owner.resources.child owner.resources.childRelease owner.resources.rootExitObserved registration
                    owner.resources.stdoutLog owner.resources.stderrLog stdoutPump stderrPump
                    runtimeOwner owner.resources.closeStdinHandle spec.drainTimeoutMs
                    supervisor (← Std.Mutex.new OperationState.live) spec.stdinLock))

def LaunchCleanupOwner.CompletesPostSpawn (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig) (readyName : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before : world) (handle : Handle) (after : world) : Prop := ∃ spec,
  semantics.execute (completePostSpawnLaunch launcher spec child readyName owner stdout stderr) before (.ok handle) after

def LaunchCleanupOwner.ProgressesPostSpawn (semantics : Process.Effect.MonadSemantics IO world)
    (partialIO : Process.Effect.PrefixSemantics IO semantics)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig) (readyName : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) : Prop := ∃ spec,
  partialIO.progress (completePostSpawnLaunch launcher spec child readyName owner stdout stderr) before after

def LaunchCleanupOwner.StartupControl (owner : LaunchCleanupOwner)
    (property : Fd → Std.Mutex (Option RootEffects.Observation) → Prop) : Prop :=
  property owner.resources.runtimeDirectory.descriptor owner.resources.rootExitObserved

def LaunchCleanupOwner.SupervisorCell (owner : LaunchCleanupOwner)
    (property : Std.Mutex Model.Managed.State → Prop) : Prop := property owner.resources.supervisor

def LaunchCleanupOwner.ContainmentAction (owner : LaunchCleanupOwner)
    (property : IO Unit → Prop) : Prop := property (ContainmentEffects.run owner.resources.target)

def LaunchCleanupOwner.ContainmentCell (owner : LaunchCleanupOwner)
    (property : Std.Mutex ContainmentEffects.Target → Prop) : Prop := property owner.resources.target

def Handle.LaunchedFrom (handle : Handle) (owner : LaunchCleanupOwner)
    (registration : Registration) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) : Prop :=
  handle.child = owner.resources.child ∧ handle.childRelease = owner.resources.childRelease ∧
    handle.registration = registration ∧ handle.stdoutPump = stdout ∧ handle.stderrPump = stderr ∧
    handle.runtimeDirectory = owner.resources.runtimeDirectory ∧ handle.supervisor = owner.resources.supervisor ∧
    handle.rootExitObserved = owner.resources.rootExitObserved ∧
    handle.closeStdinHandle = owner.resources.closeStdinHandle

private def completeWithWorkers (launcher : Launcher) (spec : ValidatedSpec)
    (child : IO.Process.Child PipedConfig) (readyName : String) (owner : LaunchCleanupOwner) :
    IO (Except Error Handle) := do
  owner.resources.target.atomically do
    set (ContainmentEffects.Target.local child owner.resources.rootExitObserved)
  let stdout ← PumpEffects.startPublished child .stdout owner.resources.stdoutLog
    spec.stdoutSink spec.stdoutEnd (containTarget owner.resources.target) owner.resources.stdoutPump
  let stderr ← PumpEffects.startPublished child .stderr owner.resources.stderrLog
    spec.stderrSink none (containTarget owner.resources.target) owner.resources.stderrPump
  completePostSpawnLaunch launcher spec child readyName owner stdout stderr

def LaunchCleanupOwner.StartsPostSpawn (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig) (readyName : String)
    (before : world) (handle : Handle) (after : world) : Prop := ∃ spec,
  semantics.execute (completeWithWorkers launcher spec child readyName owner) before (.ok handle) after

def LaunchCleanupOwner.ProgressesWithWorkers (semantics : Process.Effect.MonadSemantics IO world)
    (partialIO : Process.Effect.PrefixSemantics IO semantics)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig) (readyName : String)
    (before after : world) : Prop := ∃ spec,
  partialIO.progress (completeWithWorkers launcher spec child readyName owner) before after

def LaunchCleanupOwner.PumpCell (owner : LaunchCleanupOwner) (stream : OutputStream)
    (property : Fd → IO.Ref (Option (PumpEffects.Worker stream)) → Prop) : Prop :=
  match stream with
  | .stdout => property owner.resources.stdoutLog owner.resources.stdoutPump
  | .stderr => property owner.resources.stderrLog owner.resources.stderrPump

def LaunchCleanupOwner.ActivatesTarget (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : world) : Prop :=
  semantics.execute (owner.resources.target.atomically
    (set (ContainmentEffects.Target.local child owner.resources.rootExitObserved))) before () after

def LaunchCleanupOwner.TargetProgresses (semantics : Process.Effect.MonadSemantics IO world)
    (partialIO : Process.Effect.PrefixSemantics IO semantics)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : world) : Prop :=
  partialIO.progress (owner.resources.target.atomically
    (set (ContainmentEffects.Target.local child owner.resources.rootExitObserved))) before after

def LaunchCleanupOwner.BeforeWorkers (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : world) : Prop :=
  ∃ (childAt retainedAt : world) (retained : IO.Ref (Option LaunchCleanupOwner)),
    semantics.execute (owner.resources.child.atomically
      (set (some (StdinEffects.ChildState.piped child) : Option StdinEffects.ChildState))) before () childAt ∧
    semantics.execute (retained.set (some owner)) childAt () retainedAt ∧
    owner.ActivatesTarget semantics child retainedAt after

def LaunchCleanupOwner.LocalCustodyCell (owner : LaunchCleanupOwner)
    (property : (cell : Type) → IO.Ref cell → cell → Prop) : Prop :=
  property RetainedLaunchCustody owner.resources.custody .local

def LaunchCleanupOwner.CreatedResourcesBetween (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  ∃ directoryPath stdoutPath stderrPath directoryAt stdoutAt,
    semantics.execute (openPrivateDirectory directoryPath)
      before (.ok owner.resources.runtimeDirectory.descriptor) directoryAt ∧
    LogEffects.Opened semantics "stdout log" stdoutPath directoryAt owner.resources.stdoutLog stdoutAt ∧
    LogEffects.Opened semantics "stderr log" stderrPath stdoutAt owner.resources.stderrLog after

def LaunchCleanupOwner.CreatedResources (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) : Prop := ∃ before after, owner.CreatedResourcesBetween semantics before after

def LaunchCleanupOwner.AllocatedCells (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  ∃ supervisorAt targetAt runtimeAt stdoutAt stderrAt custodyAt containmentAt childAt releaseAt rootAt,
    semantics.execute (liftM (Std.Mutex.new Model.Managed.State.prepared)) before owner.resources.supervisor supervisorAt ∧
    semantics.execute (liftM (Std.Mutex.new ContainmentEffects.Target.inactive)) supervisorAt owner.resources.target targetAt ∧
    semantics.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
      RuntimeDirectoryEffects.CacheState owner.resources.runtimeDirectory.descriptor owner.resources.runtimeDirectory.readyName)))
      targetAt owner.resources.runtimeDirectory.state runtimeAt ∧
    semantics.execute (IO.mkRef (none : Option (PumpEffects.Worker .stdout))) runtimeAt owner.resources.stdoutPump stdoutAt ∧
    semantics.execute (IO.mkRef (none : Option (PumpEffects.Worker .stderr))) stdoutAt owner.resources.stderrPump stderrAt ∧
    semantics.execute (IO.mkRef RetainedLaunchCustody.local) stderrAt owner.resources.custody custodyAt ∧
    semantics.execute (liftM (Std.Mutex.new (none : Option (Task (Except IO.Error Unit))))) custodyAt owner.resources.containmentTask containmentAt ∧
    semantics.execute (liftM (Std.Mutex.new (none : Option StdinEffects.ChildState))) containmentAt owner.resources.child childAt ∧
    semantics.execute (liftM (Std.Mutex.new (none : Option StdinEffects.Release))) childAt owner.resources.childRelease releaseAt ∧
    semantics.execute (liftM (Std.Mutex.new (none : Option RootEffects.Observation))) releaseAt owner.resources.rootExitObserved rootAt ∧
    semantics.execute (liftM (Std.Mutex.new (none : Option LaunchCompletion))) rootAt owner.resources.completion after

def LaunchCleanupOwner.BeforeSpawn (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : world) : Prop :=
  ∃ (createdAt namedAt environmentAt spawnBefore : world) (environment : Array (String × String))
    (arguments : IO.Process.SpawnArgs),
    owner.CreatedResourcesBetween semantics before createdAt ∧
    ReadyNameEffects.Generated semantics createdAt owner.resources.runtimeDirectory.readyName namedAt ∧
    semantics.execute Std.Internal.UV.System.osEnviron namedAt environment environmentAt ∧
    owner.AllocatedCells semantics environmentAt spawnBefore ∧
    semantics.execute (IO.Process.spawn {arguments with stdin := .piped, stdout := .piped, stderr := .piped})
      spawnBefore child after

def LaunchCleanupOwner.InitializedCells (semantics : Process.Effect.MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (spawnedAt publishedAt : world) : Prop :=
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (none : Option StdinEffects.ChildState)))
    before owner.resources.child after) ∧
  semantics.execute (owner.resources.child.atomically
    (set (some (StdinEffects.ChildState.piped child) : Option StdinEffects.ChildState))) spawnedAt () publishedAt ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (none : Option StdinEffects.Release)))
    before owner.resources.childRelease after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (none : Option RootEffects.Observation)))
    before owner.resources.rootExitObserved after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (none : Option LaunchCompletion)))
    before owner.resources.completion after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
      RuntimeDirectoryEffects.CacheState owner.resources.runtimeDirectory.descriptor owner.resources.runtimeDirectory.readyName)))
    before owner.resources.runtimeDirectory.state after) ∧
  (∃ before after, semantics.execute (IO.mkRef (none : Option (PumpEffects.Worker .stdout)))
    before owner.resources.stdoutPump after) ∧
  (∃ before after, semantics.execute (IO.mkRef (none : Option (PumpEffects.Worker .stderr)))
    before owner.resources.stderrPump after) ∧
  (∃ before after, semantics.execute (IO.mkRef RetainedLaunchCustody.local)
    before owner.resources.custody after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new Model.Managed.State.prepared))
    before owner.resources.supervisor after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new ContainmentEffects.Target.inactive))
    before owner.resources.target after) ∧
  (∃ before after, semantics.execute (liftM (Std.Mutex.new (none : Option (Task (Except IO.Error Unit)))))
    before owner.resources.containmentTask after)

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
                  let target ← Std.Mutex.new ContainmentEffects.Target.inactive
                  let runtimeState ←
                    Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
                      RuntimeDirectoryState runtimeDirectory readyName)
                  let stdoutPumpRef ← IO.mkRef none
                  let stderrPumpRef ← IO.mkRef none
                  let custody ← IO.mkRef RetainedLaunchCustody.local
                  let containmentTask ← Std.Mutex.new none
                  let childOwner ←
                    Std.Mutex.new (none : Option ActiveChild)
                  let childRelease ← Std.Mutex.new (none : Option ChildRelease)
                  let rootExitObserved ← Std.Mutex.new (none : Option RootEffects.Observation)
                  let completion ← Std.Mutex.new (none : Option LaunchCompletion)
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
                        set (some (StdinEffects.ChildState.piped child) :
                          Option ActiveChild)
                      let runtimeOwner : RuntimeDirectoryOwner := {
                        descriptor := runtimeDirectory
                        readyName
                        closeDescriptor := spec.hooks.closeRuntimeDirectory
                        state := runtimeState
                      }
                      let owner : LaunchCleanupOwner := .mk {
                        rootPid := child.pid
                        child := childOwner
                        childRelease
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
                        completion
                      }
                      retainedOwner.set (some owner)
                      let completed : Except Error Handle ←
                        try completeWithWorkers launcher spec child readyName owner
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

def Launcher.LaunchesCore (semantics : Process.Effect.MonadSemantics IO world)
    (launcher : Launcher) (retained : IO.Ref (Option LaunchCleanupOwner))
    (before : world) (handle : Handle) (after : world) : Prop := ∃ spec,
  semantics.execute (launchValidatedCore launcher spec retained) before (.ok handle) after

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
      match ← validate launcher spec with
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
