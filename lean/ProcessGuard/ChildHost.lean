module

public import ProcessGuard.Constants
public import ProcessGuard.Model
public import ProcessGuard.Posix
public import Process.Effect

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

namespace ReadyRetryEffects

open Process.Effect Posix

inductive Operation : Type → Type where
  | unlink (directory : Fd) (name : String) : Operation (SysResult Unit)
  | read (descriptor : Fd) (maximum : UInt32) : Operation (SysResult ByteArray)

def invoke : {α : Type} → Operation α → IO α
  | _, .unlink directory name => Posix.unlinkAt directory name
  | _, .read descriptor maximum => Posix.read descriptor maximum

def removeMachine (directory : Fd) (name : String) : Machine Operation Unit (SysResult Unit) where
  step _ := .call (.unlink directory name) fun result =>
    .done (match result with
      | .ok () => .inl (.ok ())
      | .error error =>
          if error == Errno.interrupted then .inr ()
          else if error == Errno.notFound then .inl (.ok ())
          else .inl (.error error))

def readMachine (descriptor : Fd) (expectedSize : Nat) :
    Machine Operation ByteArray (SysResult ByteArray) where
  step accumulator :=
    if accumulator.size > expectedSize then .done (.inl (.error Errno.permissionDenied))
    else .call (.read descriptor (UInt32.ofNat (expectedSize + 1 - accumulator.size))) fun result =>
      .done (match result with
        | .error error =>
            if error == Errno.interrupted then .inr accumulator else .inl (.error error)
        | .ok bytes =>
            if bytes.isEmpty then .inl (.ok accumulator) else .inr (accumulator ++ bytes))

end ReadyRetryEffects

private def removeReadyTemporary
    (directory : Posix.Fd) (name : String) : IO (Posix.SysResult Unit) := do
  return (← (ReadyRetryEffects.removeMachine directory name).interpret ReadyRetryEffects.invoke ()).val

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

private def readReadyTemporaryBytes
    (descriptor : Posix.Fd) (expectedSize : Nat)
    (accumulator : ByteArray := ByteArray.empty) :
    IO (Posix.SysResult ByteArray) := do
  return (← (ReadyRetryEffects.readMachine descriptor expectedSize).interpret
    ReadyRetryEffects.invoke accumulator).val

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

namespace GateEffects

open Process.Effect Posix

inductive Operation : Type → Type where
  | clock : Operation (SysResult UInt64)
  | poll (milliseconds : UInt32) : Operation (SysResult PollResult)
  | read : Operation (SysResult ByteArray)

def invoke : {α : Type} → Operation α → IO α
  | _, .clock => Posix.monotonicMilliseconds
  | _, .poll milliseconds => Posix.pollOne (UInt32.ofNat defaultControlFd) milliseconds
  | _, .read => Posix.read (UInt32.ofNat defaultControlFd) 1

def step (timeoutMilliseconds : Nat) : Option UInt64 →
    Program Operation (Sum (SysResult Unit) (Option UInt64))
  | none => .call .clock fun result => .done (match result with
      | .error error => .inl (.error error)
      | .ok started => .inr (some (started + UInt64.ofNat timeoutMilliseconds)))
  | some deadline => .call .clock fun result =>
      match result with
      | .error error => .done (.inl (.error error))
      | .ok now =>
          if now >= deadline then .done (.inl (.error Errno.timedOut))
          else .call (.poll (UInt32.ofNat (min (deadline - now).toNat intMax))) fun result =>
            match result with
            | .error error => .done (if error == Errno.interrupted then .inr (some deadline)
                else .inl (.error error))
            | .ok events =>
                if events.error || events.invalid then .done (.inl (.error Errno.brokenPipe))
                else if events.readable || events.hangup then .call .read fun result =>
                  .done (match result with
                    | .error error => if error == Errno.interrupted then .inr (some deadline)
                        else .inl (.error error)
                    | .ok bytes => match bytes.data[0]? with
                        | none => .inl (.error Errno.brokenPipe)
                        | some byte => if byte == childHostGateByte then .inl (.ok ())
                            else .inl (.error Errno.protocol))
                else .done (.inr (some deadline))

def machine (timeoutMilliseconds : Nat) : Machine Operation (Option UInt64) (SysResult Unit) :=
  ⟨step timeoutMilliseconds⟩

def checked (timeoutMilliseconds : Nat) :
    IO {result // ∃ trace, (machine timeoutMilliseconds).Executes none trace result} :=
  (machine timeoutMilliseconds).interpret invoke none

end GateEffects

private def awaitGate (timeoutMilliseconds : Nat) : IO (Posix.SysResult Unit) := do
  return (← GateEffects.checked timeoutMilliseconds).val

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

private inductive ChildHostOperation : Type → Type where
  | umask : ChildHostOperation Unit
  | pid : ChildHostOperation Posix.Pid
  | establishGroup (pid : Posix.Pid) : ChildHostOperation (Posix.SysResult Unit)
  | group : ChildHostOperation Posix.Pid
  | publish (path : String) (pid : Posix.Pid) : ChildHostOperation (Posix.SysResult PublishedReady)
  | gate (timeout : Nat) : ChildHostOperation (Posix.SysResult Unit)
  | release (ready : PublishedReady) : ChildHostOperation (Posix.SysResult Unit)
  | unsetEnvironment : ChildHostOperation (Posix.SysResult Unit)
  | exec (command : Command) : ChildHostOperation (Posix.SysResult Unit)
  | report (message : String) : ChildHostOperation Unit

private def invokeChildHost : {α : Type} → ChildHostOperation α → IO α
  | _, .umask => Posix.setPrivateUmask
  | _, .pid => Posix.getpid
  | _, .establishGroup pid => establishOwnProcessGroup pid
  | _, .group => Posix.getpgrp
  | _, .publish path pid => publishReady path pid
  | _, .gate timeout => awaitGate timeout
  | _, .release ready => ready.release
  | _, .unsetEnvironment => Posix.unsetGuardEnvironment
  | _, .exec command => Posix.execvp command.toArray
  | _, .report message => bestEffortError message

private def executeChildProgram (command : Command) : Process.Effect.Program ChildHostOperation UInt32 :=
  .call .unsetEnvironment fun _ => .call (.exec command) fun result =>
    match result with
    | .error error => .call (.report
        s!"process-guard child-host: could not execute {command.executable}: {Posix.strerror error}")
        fun _ => .done 127
    | .ok () => .done 0

private def childHostProgram (options : ChildHostOptions) :
    Process.Effect.Program ChildHostOperation UInt32 :=
  .call .umask fun _ => .call .pid fun processId =>
    .call (.establishGroup processId) fun result =>
      match result with
      | .error error => .call (.report
          s!"process-guard child-host: could not create process group: {Posix.strerror error}")
          fun _ => .done gateFailureCode
      | .ok () => .call .group fun processGroup =>
          if processGroup != processId then
            .call (.report "process-guard child-host: process is not its group leader")
              fun _ => .done gateFailureCode
          else .call (.publish options.readyFile processId) fun result =>
            match result with
            | .error error => .call (.report
                s!"process-guard child-host: could not publish readiness: {Posix.strerror error}")
                fun _ => .done gateFailureCode
            | .ok published => .call (.gate options.startupTimeoutMs) fun result =>
                match result with
                | .error error => .call (.release published) fun _ => .call (.report
                    s!"process-guard child-host: startup gate failed: {Posix.strerror error}")
                    fun _ => .done gateFailureCode
                | .ok () => .call (.release published) fun result =>
                    match result with
                    | .error error => .call (.report
                        s!"process-guard child-host: could not remove readiness: {Posix.strerror error}")
                        fun _ => .done gateFailureCode
                    | .ok () => executeChildProgram options.command

/--
Run child-host mode. On success `execvp` replaces this process, preserving its
PID and registered process-group identity. Setup and gate failures return 125;
an `execvp` failure returns 127.
-/
def runChildHost (options : ChildHostOptions) : IO UInt32 := do
  return (← (childHostProgram options).interpret invokeChildHost).val

end ProcessGuard
