module

public import ProcessGuard.Constants
public import ProcessGuard.Model
public import ProcessGuard.Posix

public section

/-!
# Managed-child host

The short-lived child-host process closes the race between creating a managed
process group and registering that group with the independent supervisor.  It
publishes its group-leader PID, waits for the daemon's one-byte release gate,
then `execvp`s the requested command without changing PID.
-/

namespace ProcessGuard

private def bestEffortError (message : String) : IO Unit := do
  try
    IO.eprintln message
  catch _ =>
    pure ()

/-!
The ready name is the publication boundary.  Constructing that name directly
would expose an empty (and, in principle, partially written) file to the
manager.  The manager deliberately rejects every present file that is not an
already-complete private payload, so readiness is prepared under a private
temporary name and linked into place only after write, fsync, and close all
succeed.
-/

/-- Narrow observation seams for deterministic ready-publication tests. -/
structure ReadyPublicationHooks where
  afterTemporaryCreated : String → IO (Posix.SysResult Unit) :=
    fun _ => pure (.ok ())
  beforePublish : String → IO (Posix.SysResult Unit) :=
    fun _ => pure (.ok ())

/-- The bounded same-directory construction name owned by one final ready name. -/
def readyTemporaryName (readyName : String) : String :=
  readyName ++ ".tmp"

/--
Callable authority for removing a published readiness announcement.  The
constructor is private so a value can only be obtained together with the exact
validated directory descriptor and flat names used by the publication commit.
-/
private structure PublishedReady where
  mk ::
  directory : Posix.Fd
  readyName : String
  temporaryName : String

private def finishReadyTemporary
    (descriptor : Posix.Fd) (result : Posix.SysResult Posix.FileIdentity) :
    IO (Posix.SysResult Posix.FileIdentity) := do
  let closeResult ← Posix.close descriptor
  match result with
  | .error error => pure (.error error)
  | .ok identity =>
      match closeResult with
      | .error error => pure (.error error)
      | .ok () => pure (.ok identity)

private partial def removeReadyTemporary
    (directory : Posix.Fd) (name : String) : IO (Posix.SysResult Unit) := do
  match ← Posix.unlinkAt directory name with
  | .ok () => pure (.ok ())
  | .error error =>
      if error == Posix.Errno.interrupted then
        removeReadyTemporary directory name
      else if error == Posix.Errno.notFound then
        pure (.ok ())
      else
        pure (.error error)

namespace PublishedReady

/--
Remove both names relative to the exact directory used for publication, then
consume that directory capability.  All cleanup operations run even if an
earlier one fails, with the first failure retained for diagnosis.
-/
private def release (published : PublishedReady) : IO (Posix.SysResult Unit) := do
  let readyResult ← removeReadyTemporary published.directory published.readyName
  let temporaryResult ←
    removeReadyTemporary published.directory published.temporaryName
  let closeResult ← Posix.close published.directory
  match readyResult, temporaryResult, closeResult with
  | .error error, _, _ => pure (.error error)
  | .ok (), .error error, _ => pure (.error error)
  | .ok (), .ok (), result => pure result

end PublishedReady

private def runReadyPublicationHook
    (hook : String → IO (Posix.SysResult Unit)) (temporary : String) :
    IO (Posix.SysResult Unit) := do
  try
    hook temporary
  catch _ =>
    -- Observation hooks are test seams, not owners.  An exception must rejoin
    -- the ordinary error path so the descriptor and temporary are reclaimed.
    pure (.error Posix.Errno.io)

private def prepareReadyTemporary
    (descriptor : Posix.Fd) (temporary : String) (payload : ByteArray)
    (hooks : ReadyPublicationHooks) : IO (Posix.SysResult Posix.FileIdentity) := do
  let result ← do
    match ← Posix.fchmod600 descriptor with
    | .error error => pure (.error error)
    | .ok () =>
        match ← Posix.validatePrivateEmptyFile descriptor with
        | .error error => pure (.error error)
        | .ok identity =>
            match ← runReadyPublicationHook hooks.afterTemporaryCreated temporary with
            | .error error => pure (.error error)
            | .ok () =>
                match ← Posix.writeAll descriptor payload with
                | .error error => pure (.error error)
                | .ok () =>
                    match ← Posix.fsync descriptor with
                    | .error error => pure (.error error)
                    | .ok () => pure (.ok identity)
  finishReadyTemporary descriptor result

private partial def readReadyTemporaryBytes
    (descriptor : Posix.Fd) (expectedSize : Nat)
    (accumulator : ByteArray := ByteArray.empty) :
    IO (Posix.SysResult ByteArray) := do
  if accumulator.size > expectedSize then
    pure (.error Posix.Errno.permissionDenied)
  else
    -- Read one byte beyond the expected payload before accepting EOF.  The
    -- fstat size check is therefore not the sole content bound.
    let maximum := UInt32.ofNat (expectedSize + 1 - accumulator.size)
    match ← Posix.read descriptor maximum with
    | .error error =>
        if error == Posix.Errno.interrupted then
          readReadyTemporaryBytes descriptor expectedSize accumulator
        else
          pure (.error error)
    | .ok bytes =>
        if bytes.isEmpty then
          pure (.ok accumulator)
        else
          readReadyTemporaryBytes descriptor expectedSize (accumulator ++ bytes)

private def verifyReadyTemporary
    (directory : Posix.Fd) (temporary : String)
    (expectedIdentity : Posix.FileIdentity) (payload : ByteArray) :
    IO (Posix.SysResult Unit) := do
  match ← Posix.openPrivateInputAt directory temporary (UInt64.ofNat payload.size) with
  | .error error => pure (Except.error error)
  | .ok (descriptor, size) =>
      let result : Posix.SysResult Unit ← do
        if size != UInt64.ofNat payload.size then
          pure (Except.error Posix.Errno.permissionDenied)
        else
          match ← Posix.validateExactPrivateFile descriptor expectedIdentity
              (UInt64.ofNat payload.size) with
          | .error error => pure (Except.error error)
          | .ok () =>
              match ← readReadyTemporaryBytes descriptor payload.size with
              | .error error => pure (Except.error error)
              | .ok actual =>
                  if actual == payload then
                    pure (Except.ok ())
                  else
                    pure (Except.error Posix.Errno.permissionDenied)
      let closeResult ← Posix.close descriptor
      match result with
      | .error error => pure (Except.error error)
      | .ok () => pure closeResult

/--
Publish one complete child-host readiness payload without replacing any entry
already present at the final name.  `linkat` is the portable same-directory
no-replace commit point; the temporary link is cleaned on every pre-commit
failure and best-effort after a successful commit.
-/
private def publishReadyOwnedWithHooks
    (path : String) (processId : Posix.Pid)
    (hooks : ReadyPublicationHooks) : IO (Posix.SysResult PublishedReady) := do
  let readyPath : System.FilePath := path
  match readyPath.parent, readyPath.fileName with
  | some parent, some readyName =>
      match ← Posix.openPrivateDirectory parent.toString with
      | .error error => pure (.error error)
      | .ok directory =>
          let temporary := readyTemporaryName readyName
          match ← Posix.openPrivateOutputAt directory temporary with
          | .error error =>
              discard <| Posix.close directory
              pure (.error error)
          | .ok descriptor =>
              let payload := s!"READY {childHostProtocolVersion} {processId}\n" |>.toUTF8
              match ← prepareReadyTemporary descriptor temporary payload hooks with
              | .error error =>
                  discard <| removeReadyTemporary directory temporary
                  discard <| Posix.close directory
                  pure (.error error)
              | .ok identity =>
                  match ← runReadyPublicationHook hooks.beforePublish temporary with
                  | .error error =>
                      discard <| removeReadyTemporary directory temporary
                      discard <| Posix.close directory
                      pure (.error error)
                  | .ok () =>
                      match ← verifyReadyTemporary directory temporary identity payload with
                      | .error error =>
                          discard <| removeReadyTemporary directory temporary
                          discard <| Posix.close directory
                          pure (.error error)
                      | .ok () =>
                          -- The private 0700 parent excludes other UIDs.  A
                          -- malicious same-UID actor could still replace this
                          -- pathname between verification and portable
                          -- `linkat`; eliminating that final gap requires a
                          -- Linux-specific descriptor-link/rename primitive or
                          -- a different protocol.  Same-UID processes are in
                          -- the controller's trust boundary here.
                          match ← Posix.linkAtNoReplace directory temporary directory readyName with
                          | .error error =>
                              discard <| removeReadyTemporary directory temporary
                              discard <| Posix.close directory
                              pure (.error error)
                          | .ok () =>
                              -- The final link is already complete.  Keep the
                              -- validated directory open through the release
                              -- gate, while eagerly dropping the construction
                              -- link when possible.
                              match ← removeReadyTemporary directory temporary with
                              | .ok () => pure ()
                              | .error error =>
                                  bestEffortError
                                    s!"process-guard child-host: could not remove ready temporary: {Posix.strerror error}"
                              pure (.ok (.mk directory readyName temporary))
  | _, _ => pure (.error Posix.Errno.invalidArgument)

/--
Test seam for observing the publication stages.  Production retains the
private publication owner through the release gate; this wrapper deliberately
closes only that directory capability and leaves the final link available to
the test's independently opened directory descriptor.
-/
def publishReadyWithHooks
    (path : String) (processId : Posix.Pid)
    (hooks : ReadyPublicationHooks) : IO (Posix.SysResult Unit) := do
  match ← publishReadyOwnedWithHooks path processId hooks with
  | .error error => pure (.error error)
  | .ok published =>
      match ← Posix.close published.directory with
      | .ok () => pure (.ok ())
      | .error error =>
          -- Publication already committed.  As in production, a post-commit
          -- close report cannot turn visible readiness into a false failure.
          bestEffortError
            s!"process-guard child-host: could not close ready directory: {Posix.strerror error}"
          pure (.ok ())

private def publishReady (path : String) (processId : Posix.Pid) :
    IO (Posix.SysResult PublishedReady) :=
  publishReadyOwnedWithHooks path processId {}

private partial def awaitGateUntil (deadline : UInt64) : IO (Posix.SysResult Unit) := do
  match ← Posix.monotonicMilliseconds with
  | .error error => pure (.error error)
  | .ok now =>
      if now >= deadline then
        pure (.error Posix.Errno.timedOut)
      else
        let remaining := (deadline - now).toNat
        let waitMilliseconds := UInt32.ofNat (min remaining intMax)
        match ← Posix.pollOne (UInt32.ofNat defaultControlFd) waitMilliseconds with
        | .error error =>
            if error == Posix.Errno.interrupted then
              awaitGateUntil deadline
            else
              pure (.error error)
        | .ok events =>
            if events.error || events.invalid then
              pure (.error Posix.Errno.brokenPipe)
            else if events.readable || events.hangup then
              match ← Posix.read (UInt32.ofNat defaultControlFd) 1 with
              | .error error =>
                  if error == Posix.Errno.interrupted then
                    awaitGateUntil deadline
                  else
                    pure (.error error)
              | .ok bytes =>
                  match bytes.data[0]? with
                  | none => pure (.error Posix.Errno.brokenPipe)
                  | some byte =>
                      if byte == childHostGateByte then
                        pure (.ok ())
                      else
                        pure (.error Posix.Errno.protocol)
            else
              awaitGateUntil deadline

private def awaitGate (timeoutMilliseconds : Nat) : IO (Posix.SysResult Unit) := do
  match ← Posix.monotonicMilliseconds with
  | .error error => pure (.error error)
  | .ok started =>
      awaitGateUntil (started + UInt64.ofNat timeoutMilliseconds)

private def establishOwnProcessGroup (processId : Posix.Pid) :
    IO (Posix.SysResult Unit) := do
  match ← Posix.setpgid 0 0 with
  | .ok () => pure (.ok ())
  | .error error =>
      if error == Posix.Errno.permissionDenied then
        let processGroup ← Posix.getpgrp
        if processGroup == processId then
          pure (.ok ())
        else
          pure (.error error)
      else
        pure (.error error)

private def gateFailureCode : UInt32 :=
  UInt32.ofNat childHostGateFailureExitCode

private def executeChild (command : Command) : IO UInt32 := do
  -- Both environment names are valid constants: POSIX unsetenv cannot reject
  -- them as empty names or names containing '='.
  discard Posix.unsetGuardEnvironment
  match ← Posix.execvp command.toArray with
  | .error error =>
      bestEffortError
        s!"process-guard child-host: could not execute {command.executable}: {Posix.strerror error}"
      pure 127
  | .ok () => pure 0

/--
Run child-host mode. On success `execvp` replaces this process, preserving its
PID and registered process-group identity. Setup and gate failures return 125;
an `execvp` failure returns 127.
-/
def runChildHost (options : ChildHostOptions) : IO UInt32 := do
  Posix.setPrivateUmask
  let processId ← Posix.getpid

  match ← establishOwnProcessGroup processId with
  | .error error =>
      bestEffortError
        s!"process-guard child-host: could not create process group: {Posix.strerror error}"
      pure gateFailureCode
  | .ok () =>
      let processGroup ← Posix.getpgrp
      if processGroup != processId then
        bestEffortError
          "process-guard child-host: process is not its group leader"
        pure gateFailureCode
      else
        match ← publishReady options.readyFile processId with
        | .error error =>
            bestEffortError
              s!"process-guard child-host: could not publish readiness: {Posix.strerror error}"
            pure gateFailureCode
        | .ok published =>
            match ← awaitGate options.startupTimeoutMs with
            | .error error =>
                discard <| published.release
                bestEffortError
                  s!"process-guard child-host: startup gate failed: {Posix.strerror error}"
                pure gateFailureCode
            | .ok () =>
                match ← published.release with
                | .error error =>
                    bestEffortError
                      s!"process-guard child-host: could not remove readiness: {Posix.strerror error}"
                    pure gateFailureCode
                | .ok () =>
                    executeChild options.command

end ProcessGuard
