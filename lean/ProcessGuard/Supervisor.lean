module

public import ProcessGuard.Credentials
public import ProcessGuard.Posix
public import ProcessGuard.Protocol
public import ProcessGuard.Registry
public import ProcessGuard.SupervisorInvariants
public import ProcessGuard.GroupEffects
public import ProcessGuard.Replies
public import ProcessGuard.CustodyEffects
public import ProcessGuard.ControlEffects

public section

/-!
The long-lived process supervisor.

This module deliberately keeps the lifecycle state machine in Lean.  Native
code supplies individual POSIX operations, but it never decides when a
generation is healthy, which process groups are owned, or when the generation
lock may be released.
-/

namespace ProcessGuard

open ProcessGuard.Posix

private def bestEffortError (message : String) : IO Unit := do
  try
    IO.eprintln message
  catch _ =>
    pure ()

private def reportErrno (message : String) (error : Errno) : IO Unit :=
  bestEffortError (message ++ ": " ++ Posix.strerror error)

private def closeQuietly (descriptor : Fd) : IO Unit := do
  discard <| Posix.close descriptor

private def natToUInt32 (value : Nat) : UInt32 := UInt32.ofNat value

private def natToUInt64 (value : Nat) : UInt64 := UInt64.ofNat value

inductive StopReason where
  | daemonExit
  | controlEof
  | heartbeatTimeout
  | retireRequest
  | invalidRetireRequest
  | protocolError
  | signal (number : UInt32)
  | internalError
deriving Repr, BEq

structure SupervisorState where
  private mk ::
  daemonPid : Pid
  daemonGroupHandle : Fd
  daemonStatus : Option WaitStatus := none
  controlFd : Fd
  framer : Framer := .empty
  heartbeat : HeartbeatWindow
  retireRequest : Option String
  operationLeases : Option String
  invalidOperationLeasesReported : Bool := false
  registrations : RegistrationInventory daemonPid

def SupervisorState.initial (daemonPid : Pid) (daemonGroupHandle controlFd : Fd)
    (guardPgid : Pid) (heartbeatTimeout : UInt64) (retireRequest operationLeases : Option String) :
    SupervisorState := {
  daemonPid
  daemonGroupHandle
  controlFd
  heartbeat := .configured heartbeatTimeout
  retireRequest
  operationLeases
  registrations := .empty guardPgid daemonPid
}

structure Stop where
  private mk ::
  reason : StopReason
  state : SupervisorState

private inductive ConsumeResult where
  | consumed (state : SupervisorState)
  | eof (state : SupervisorState)
  | fatal (state : SupervisorState)

private def sendResponse
    (state : SupervisorState) (response : Response) : IO Bool := do
  pure (← (SendEffects.program state.controlFd response).interpret SendEffects.invoke).val

private def consumeControl (state : SupervisorState) : IO ConsumeResult := do
  let result ← ControlEffects.Receive.run state.controlFd
    ⟨⟨state.heartbeat, state.registrations⟩, state.framer⟩
  pure <| match result.val with
    | .consumed next => .consumed { state with
        heartbeat := next.control.heartbeat, registrations := next.control.registrations,
        framer := next.framer }
    | .eof next => .eof { state with
        heartbeat := next.control.heartbeat, registrations := next.control.registrations,
        framer := next.framer }
    | .fatal next => .fatal { state with
        heartbeat := next.control.heartbeat, registrations := next.control.registrations,
        framer := next.framer }

private def reapDaemon
    (state : SupervisorState) : IO (Except Errno (Bool × SupervisorState)) := do
  if state.daemonStatus.isSome then
    pure (.ok (true, state))
  else
    match ← Posix.waitPidNoHang state.daemonPid with
    | .error error =>
        if error == Errno.interrupted then
          pure (.ok (false, state))
        else
          pure (.error error)
    | .ok none => pure (.ok (false, state))
    | .ok (some status) =>
        pure (.ok (true, { state with daemonStatus := some status }))

private partial def daemonExitAfterEof
    (attempts : Nat) (state : SupervisorState) : IO (Except Errno (Option SupervisorState)) := do
  if attempts == 0 then
    pure (.ok none)
  else
    match ← reapDaemon state with
    | .error error => pure (.error error)
    | .ok (true, state) => pure (.ok (some state))
    | .ok (false, state) =>
        discard <| Posix.sleepMilliseconds 10
        daemonExitAfterEof (attempts - 1) state

private def heartbeatPollTimeout
    (state : SupervisorState) : IO (SysResult (UInt32 × Bool)) := do
  match state.heartbeat.phase with
  | .unstarted => pure (.error Errno.invalidArgument)
  | .startup | .renewed =>
      match ← Posix.monotonicMilliseconds with
      | .error error => pure (.error error)
      | .ok now =>
          if state.heartbeat.deadlineMs ≤ now then
            pure (.ok (0, true))
          else
            let remaining := state.heartbeat.deadlineMs - now
            let timeout := min remaining (natToUInt64 pollIntervalMs)
            pure (.ok (timeout.toUInt32, false))

set_option backward.do.legacy true in
private def inspectRetirement
    (state : SupervisorState) : IO (Option StopReason × SupervisorState) := do
  let request ← Posix.inspectRetireRequest state.retireRequest
  match request, state.operationLeases with
  | .absent, _ => pure (none, state)
  | _, none => pure (some .internalError, state)
  | request, some operationLeases =>
      match ← Posix.inspectOperationLeases operationLeases with
      | .empty =>
          let reason := match request with
            | .valid => StopReason.retireRequest
            | .invalid => StopReason.invalidRetireRequest
            | .absent => StopReason.internalError
          pure (some reason, state)
      | .busy =>
          pure (none, { state with invalidOperationLeasesReported := false })
      | .invalid =>
          if !state.invalidOperationLeasesReported then
            bestEffortError
              "process-guard: invalid operation lease directory; retirement remains pending"
          pure (none, { state with invalidOperationLeasesReported := true })

def superviseStep (state : SupervisorState) : IO (Sum Stop SupervisorState) := do
  let signal ← Posix.caughtSignal
  if signal != 0 then
    pure (.inl { reason := .signal signal, state })
  else
    match ← reapDaemon state with
    | .error _ => pure (.inl { reason := .internalError, state })
    | .ok (true, state) => pure (.inl { reason := .daemonExit, state })
    | .ok (false, state) =>
        let (retirement, state) ← inspectRetirement state
        match retirement with
        | some reason => pure (.inl { reason, state })
        | none =>
            match ← heartbeatPollTimeout state with
            | .error _ => pure (.inl { reason := .internalError, state })
            | .ok (pollTimeout, deadlineReached) =>
                let deadlineBeforePoll := state.heartbeat.deadlineMs
                match ← Posix.pollOne state.controlFd pollTimeout with
                | .error error =>
                    if error == Errno.interrupted then
                      pure (.inr state)
                    else
                      pure (.inl { reason := .internalError, state })
                | .ok events =>
                    if !events.readable && !events.hangup &&
                        !events.error && !events.invalid then
                      if deadlineReached then
                        pure (.inl { reason := .heartbeatTimeout, state })
                      else
                        pure (.inr state)
                    else if events.error || events.invalid then
                      pure (.inl { reason := .protocolError, state })
                    else if events.readable || events.hangup then
                      match ← consumeControl state with
                      | .fatal state => pure (.inl { reason := .protocolError, state })
                      | .eof state =>
                          match ← daemonExitAfterEof 5 state with
                          | .error _ => pure (.inl { reason := .internalError, state })
                          | .ok (some state) => pure (.inl { reason := .daemonExit, state })
                          | .ok none => pure (.inl { reason := .controlEof, state })
                      | .consumed state =>
                          if deadlineReached &&
                              state.heartbeat.deadlineMs == deadlineBeforePoll then
                            pure (.inl { reason := .heartbeatTimeout, state })
                          else
                            pure (.inr state)
                    else
                      pure (.inr state)

inductive SuperviseOperation : Type → Type where
  | step (state : SupervisorState) : SuperviseOperation (Sum Stop SupervisorState)

def superviseInvoke : {α : Type} → SuperviseOperation α → IO α
  | _, .step state => superviseStep state

def superviseMachine : Process.Effect.Machine SuperviseOperation SupervisorState Stop where
  step state := .call (.step state) .done

private def superviseLoop (state : SupervisorState) : IO Stop := do
  pure (← superviseMachine.interpret superviseInvoke state).val

private def supervise
    (state : SupervisorState) (startupTimeoutMs : UInt64) : IO Stop := do
  match ← Posix.monotonicMilliseconds with
  | .error _ => pure { reason := .internalError, state }
  | .ok started =>
      match state.heartbeat.beginStartup started startupTimeoutMs with
      | .error _ => pure { reason := .internalError, state }
      | .ok heartbeat => superviseLoop { state with heartbeat }

private def allTargetsGone (state : SupervisorState) : IO Bool := do
  -- Neither ESRCH for the original group nor a wait error proves child exit.
  if state.daemonStatus.isNone then return false
  match ← Posix.pidfdGroupIsAlive state.daemonGroupHandle with
  | .ok true => pure false
  | .error error =>
      reportErrno "process-guard: could not inspect exact daemon group" error
      pure false
  | .ok false =>
      let rec visit : List BoundProcessGroup → IO Bool
        | [] => pure true
        | entry :: rest => do
            match ← Posix.pidfdGroupIsAlive entry.leaderHandle with
            | .ok true => pure false
            | .ok false => visit rest
            | .error error =>
                reportErrno
                  ("process-guard: could not inspect exact registered group " ++
                    toString entry.processGroup)
                  error
                pure false
      visit state.registrations.confirmed.toList

private def signalOnePidfdGroup
    (description : String) (group : Pgid) (descriptor : Fd)
    (signal : GroupSignal) : IO Unit := do
  match ← Posix.signalPidfdGroup descriptor signal with
  | .ok () => pure ()
  | .error error =>
      if error != Errno.noSuchProcess then
        reportErrno
          ("process-guard: could not signal " ++ description ++ " " ++ toString group)
          error

private def signalTargets (state : SupervisorState) (signal : GroupSignal) : IO Unit := do
  signalOnePidfdGroup "daemon group" state.registrations.daemonPgid
    state.daemonGroupHandle signal
  for entry in state.registrations.confirmed do
    let kind : ManagedSignal := match signal with
      | .term => .term
      | .kill => .kill
    let sent ← (GroupEffects.signalProgram state.registrations entry.token kind).interpret
      GroupEffects.invoke
    match sent.val with
    | .ok () => pure ()
    | .error error =>
        reportErrno
          ("process-guard: could not signal registered group " ++ toString entry.processGroup.value)
          error

/-- Tentative registrations are discarded on every guard stop without signal. -/
private def closeTentativeGroups (state : SupervisorState) : IO Unit := do
  for entry in state.registrations.toArray do
    if entry.phase == .tentative then closeQuietly entry.leaderHandle

private def closeConfirmedGroups (state : SupervisorState) : IO Unit := do
  for entry in state.registrations.confirmed do closeQuietly entry.leaderHandle

private partial def waitForTargetsLoop
    (state : SupervisorState) (timeoutMs : UInt64) (deadline : Option UInt64) :
    IO SupervisorState := do
  let (state, stopWaiting) ← match ← reapDaemon state with
    | .ok (_, state) => pure (state, false)
    | .error error => pure (state, error != Errno.noChild)
  if stopWaiting then
    pure state
  else if ← allTargetsGone state then
    pure state
  else if timeoutMs == 0 then
    pure state
  else
    match deadline with
    | none => pure state
    | some deadline =>
        match ← Posix.monotonicMilliseconds with
        | .error _ => pure state
        | .ok now =>
            if deadline ≤ now then
              pure state
            else
              discard <| Posix.sleepMilliseconds 20
              waitForTargetsLoop state timeoutMs (some deadline)

private def waitForTargets
    (state : SupervisorState) (timeoutMs : Nat) : IO SupervisorState := do
  let timeout := natToUInt64 timeoutMs
  let deadline ← match ← Posix.monotonicMilliseconds with
    | .ok started => pure (some (started + timeout))
    | .error _ => pure none
  waitForTargetsLoop state timeout deadline

/--
After the bounded KILL diagnostic threshold, retain the pidfds and lifetime
lock until the daemon is reaped, each confirmed leader has exited and each
group is definitively absent. Wait and probe errors retain custody.
-/
private partial def retainTargetsUntilGone
    (state : SupervisorState) : IO SupervisorState := do
  -- A transient pidfd_send_signal failure must not reduce KILL to a single
  -- best-effort attempt.  Retry only through the retained exact identities;
  -- the one-second cadence also rate-limits signal/probe diagnostics.
  signalTargets state .kill
  let state ← match ← reapDaemon state with
    | .ok (_, state) => pure state
    | .error _ => pure state
  if ← allTargetsGone state then
    pure state
  else
    discard <| Posix.sleepMilliseconds 1_000
    retainTargetsUntilGone state

private def terminateTargets
    (state : SupervisorState) (termTimeoutMs killTimeoutMs : Nat) :
    IO SupervisorState := do
  signalTargets state .term
  let state ← waitForTargets state termTimeoutMs
  let state ← if ← allTargetsGone state then
      pure state
    else
      signalTargets state .kill
      waitForTargets state killTimeoutMs
  if ← allTargetsGone state then
    pure state
  else
    bestEffortError
      "process-guard: targets remain live or uncertain after KILL deadline; retaining exact custody"
    retainTargetsUntilGone state

private def stopDiagnostic : StopReason → Option String
  | .heartbeatTimeout =>
      some "process-guard: daemon heartbeat timed out; retiring generation"
  | .retireRequest =>
      some "process-guard: generation retirement requested"
  | .invalidRetireRequest =>
      some "process-guard: invalid retire request; retiring generation"
  | _ => none

private def stopExitCode (stop : Stop) : UInt32 :=
  match stop.reason with
  | .daemonExit =>
      match stop.state.daemonStatus with
      | some status => Posix.waitStatusExitCode status
      | none => natToUInt32 eofExitCode
  | .signal number => 128 + number
  | _ => natToUInt32 eofExitCode

private def ensureIndependentSession : IO (SysResult Unit) := do
  let pid ← Posix.getpid
  let create := fun _ => do
    match ← Posix.setsid with
    | .ok _ => pure (.ok ())
    | .error error => pure (.error error)
  match ← Posix.getsid 0 with
  | .ok session => if session == pid then pure (.ok ()) else create ()
  | .error _ => create ()

/-- Reject kernels lacking process-group pidfd signaling before daemon effects. -/
private def preflightPidfdGroups : IO (SysResult Unit) := do
  let pid ← Posix.getpid
  match ← Posix.openProcessGroupLeader pid with
  | .error error => pure (.error error)
  | .ok descriptor => Posix.close descriptor

/-- Raise only the soft limit, preserving the administrator's hard ceiling. -/
private def ensureOpenFileSoftLimit
    (soft hard required : UInt64) : IO (SysResult UInt64) := do
  if hard < required then
    pure (.error Errno.noSpace)
  else if required ≤ soft then
    pure (.ok soft)
  else
    match ← Posix.setOpenFileLimit required hard with
    | .error error => pure (.error error)
    | .ok () => pure (.ok required)

/--
Count the current descriptor set without accepting a partial inventory. Both
the directory capability and the scan duplicate appear in the inventory; that
small over-count is deliberate supervisor headroom, not an under-reservation.
-/
private def countOpenDescriptors : IO (SysResult Nat) := do
  match ← Posix.openDirectoryWithIdentity "/proc/self/fd" with
  | .error error => pure (.error error)
  | .ok (directory, _) =>
      let scan ← Posix.listDirectoryNames directory
        (UInt32.ofNat maxDescriptorPreflightEntries)
      let closed ← Posix.close directory
      match scan with
      | .error error => pure (.error error)
      | .ok listing =>
          match listing.error with
          | some error => pure (.error error)
          | none =>
              match closed with
              | .error error => pure (.error error)
              | .ok () =>
                  if listing.names.size > maxDescriptorPreflightEntries then
                    pure (.error Errno.noSpace)
                  else
                    pure (.ok listing.names.size)

/--
Guarantee one new pidfd for every advertised registry slot in addition to the
descriptors already inherited at startup and explicit supervisor headroom.
The fixed minimum first makes the descriptor inventory possible even when the
inherited soft limit is small. Every limit change preserves the hard ceiling;
an insufficient ceiling fails before generation resources or daemon effects.
-/
private def preflightDescriptorCapacity : IO (SysResult Unit) := do
  let minimum := UInt64.ofNat requiredSupervisorOpenFileLimit
  match ← Posix.getOpenFileLimit with
  | .error error => pure (.error error)
  | .ok (soft, hard) =>
      match ← ensureOpenFileSoftLimit soft hard minimum with
      | .error error => pure (.error error)
      | .ok preliminarySoft =>
          match ← countOpenDescriptors with
          | .error error => pure (.error error)
          | .ok currentlyOpen =>
              let required := UInt64.ofNat
                (requiredOpenFileCapacity currentlyOpen)
              match ← ensureOpenFileSoftLimit preliminarySoft hard required with
              | .error error => pure (.error error)
              | .ok _ => pure (.ok ())

private inductive DirectChildObservation where
  /-- `waitpid` consumed the exact positive-spawn child. -/
  | exited
  /-- The exact child remained waitable throughout the bounded observation. -/
  | pending
  /-- Wait authority or some other fact needed to identify the child was lost. -/
  | uncertain (error : Errno)

private partial def awaitDirectChildExit
    (pid : Pid) (attempts : Nat) : IO DirectChildObservation := do
  if attempts == 0 then pure .pending
  else
    match ← Posix.waitPidNoHang pid with
    | .ok (some _) => pure .exited
    | .error error =>
        if error == Errno.interrupted then awaitDirectChildExit pid attempts
        else pure (.uncertain error)
    | .ok none =>
        discard <| Posix.sleepMilliseconds 10
        awaitDirectChildExit pid (attempts - 1)

/--
Converge the direct child after the post-spawn pidfd bind fails.  The child is
not reaped before the one positive-PID KILL, so its PID cannot be reused.
`ECHILD` is uncertainty, not convergence: in that state the PID may already
have been reused and therefore must not be signaled.  No numeric process-group
operation is permitted on this path.
-/
private def containUnboundDaemon (pid : Pid) (controlFd : Fd) : IO Unit := do
  closeQuietly controlFd
  match ← awaitDirectChildExit pid 10 with
  | .exited => pure ()
  | .uncertain error =>
      reportErrno
        "process-guard: lost wait authority for unbound daemon child"
        error
  | .pending =>
      match ← Posix.signalProcess pid .kill with
      | .ok () => pure ()
      | .error error =>
          if error != Errno.noSuchProcess then
            reportErrno "process-guard: could not contain unbound daemon child" error
      match ← awaitDirectChildExit pid 500 with
      | .exited => pure ()
      | .pending =>
          bestEffortError
            "process-guard: unbound daemon child did not converge after direct-PID KILL"
      | .uncertain error =>
          reportErrno
            "process-guard: lost wait authority after containing unbound daemon child"
            error

private partial def holdPoisonedGeneration
    (credentialDirectory : Fd) (lifetimeLock : Option Fd) : IO α := do
  -- Keeping these capabilities reachable deliberately prevents a successor
  -- from claiming a generation whose descendant ownership cannot be proven.
  -- Only external SIGKILL/process death can release this fail-closed custody.
  discard <| Posix.sleepMilliseconds 1_000
  holdPoisonedGeneration credentialDirectory lifetimeLock

private def poisonUnboundGeneration
    (credentialDirectory : Fd) (lifetimeLock : Option Fd) : IO α := do
  clearRuntimeCredentials credentialDirectory lifetimeLock
  bestEffortError
    "process-guard: exact daemon-group identity is uncertain; retaining the generation lock indefinitely"
  holdPoisonedGeneration credentialDirectory lifetimeLock

private def runOwnedGeneration
    (options : SupervisorOptions)
    (credentialDirectory : Fd)
    (lifetimeLock : Option Fd) : IO UInt32 := do
  let bootstrapFd := natToUInt32 options.bootstrapFd
  match ← materializeBootstrap bootstrapFd credentialDirectory options.bootstrapName with
  | .error error =>
      reportErrno "process-guard: could not materialize daemon bootstrap" error
      closeQuietly bootstrapFd
      releaseGenerationResources credentialDirectory lifetimeLock
      pure (natToUInt32 eofExitCode)
  | .ok () =>
      match ← Posix.close bootstrapFd with
      | .error error =>
          reportErrno "process-guard: could not close daemon bootstrap source" error
          releaseGenerationResources credentialDirectory lifetimeLock
          pure (natToUInt32 eofExitCode)
      | .ok () =>
          let controlFd := natToUInt32 options.controlFd
          match ← Posix.socketPair controlFd (natToUInt32 options.controlRequestTimeoutMs) with
          | .error error =>
              reportErrno "process-guard: could not create control socket" error
              releaseGenerationResources credentialDirectory lifetimeLock
              pure (natToUInt32 eofExitCode)
          | .ok sockets =>
              match ← Posix.spawnDaemon
                  options.command.toArray sockets.child sockets.guard controlFd with
              | .error error =>
                  reportErrno "process-guard: could not start daemon" error
                  closeQuietly sockets.guard
                  closeQuietly sockets.child
                  releaseGenerationResources credentialDirectory lifetimeLock
                  pure (natToUInt32 eofExitCode)
              | .ok daemonPid =>
                  closeQuietly sockets.child
                  match ← Posix.openProcessGroupLeader daemonPid with
                  | .error error =>
                      -- Closing the control endpoint contains cooperative
                      -- daemons.  Reaping or directly killing the positive
                      -- spawn PID is hygiene only: even ESRCH says nothing
                      -- about descendants that may have forked before leader
                      -- exit.  Without an exact group handle every bind
                      -- failure poisons this generation indefinitely.  Never
                      -- replace the failed pidfd bind with numeric signaling.
                      reportErrno
                        "process-guard: could not bind exact daemon group identity"
                        error
                      containUnboundDaemon daemonPid sockets.guard
                      poisonUnboundGeneration credentialDirectory lifetimeLock
                  | .ok daemonGroupHandle =>
                      let guardPgid ← Posix.getpgrp
                      let initial := SupervisorState.initial daemonPid daemonGroupHandle sockets.guard guardPgid
                        (natToUInt64 options.heartbeatTimeoutMs) options.retireRequest options.operationLeases
                      let stop ← supervise initial
                        (natToUInt64 options.startupHeartbeatTimeoutMs)
                      closeQuietly stop.state.controlFd
                      closeTentativeGroups stop.state
                      let state ← terminateTargets
                        stop.state options.termTimeoutMs options.killTimeoutMs
                      closeConfirmedGroups state
                      closeQuietly state.daemonGroupHandle
                      releaseGenerationResources credentialDirectory lifetimeLock
                      match stopDiagnostic stop.reason with
                      | some diagnostic => bestEffortError diagnostic
                      | none => pure ()
                      pure (stopExitCode { stop with state })

private def runSupervisorCore (options : SupervisorOptions) : IO UInt32 := do
  Posix.setPrivateUmask
  match ← Posix.resetChildSignalDisposition with
  | .error error =>
      reportErrno "process-guard: could not reset inherited SIGCHLD disposition" error
      closeQuietly (natToUInt32 options.bootstrapFd)
      pure (natToUInt32 eofExitCode)
  | .ok () =>
    match ← Posix.installSignalHandlers with
    | .error error =>
        reportErrno "process-guard: could not install signal handlers" error
        closeQuietly (natToUInt32 options.bootstrapFd)
        pure (natToUInt32 eofExitCode)
    | .ok () =>
      match ← ensureIndependentSession with
      | .error error =>
          reportErrno "process-guard: could not detach into a new session" error
          pure (natToUInt32 eofExitCode)
      | .ok () =>
          match ← preflightDescriptorCapacity with
          | .error error =>
              reportErrno
                "process-guard: could not reserve descriptor capacity for the complete process-group registry"
                error
              closeQuietly (natToUInt32 options.bootstrapFd)
              pure (natToUInt32 eofExitCode)
          | .ok () =>
            match ← preflightPidfdGroups with
            | .error error =>
                reportErrno
                  "process-guard: Linux 6.9 process-group pidfd support is required"
                  error
                closeQuietly (natToUInt32 options.bootstrapFd)
                pure (natToUInt32 eofExitCode)
            | .ok () =>
              match ← Posix.openPrivateDirectoryWithIdentity options.credentialDirectory with
          | .error error =>
              reportErrno "process-guard: could not bind private credential directory" error
              closeQuietly (natToUInt32 options.bootstrapFd)
              pure (natToUInt32 eofExitCode)
          | .ok (credentialDirectory, identity) =>
              let lifetimeResult : SysResult (Option Fd) ← match options.lifetimeLock with
                | none => pure (Except.ok none)
                | some path => do
                    match ← Posix.acquireLifetimeLock path (some identity) with
                    | .ok descriptor => pure (Except.ok (some descriptor))
                    | .error error => pure (Except.error error)
              match lifetimeResult with
              | .error error =>
                  reportErrno "process-guard: could not acquire lifetime lock" error
                  closeQuietly (natToUInt32 options.bootstrapFd)
                  closeQuietly credentialDirectory
                  pure (natToUInt32 eofExitCode)
              | .ok lifetimeLock =>
                  runOwnedGeneration options credentialDirectory lifetimeLock

/--
Bind an independent nonblocking writer before acquiring custody. Only pipes
and terminals are eligible. Regular files ignore O_NONBLOCK and writes can
raise SIGXFSZ. Never change the launcher's or daemon's file status flags.
-/
private def openDiagnostic (stderr : IO.FS.Stream) : IO (Option Fd) := do
  let .ok stat ← Posix.statDescriptor 2 | return none
  if stat.typeBits != Constants.fifoType then
    unless stat.typeBits == Constants.characterDeviceType && (← stderr.isTty) do return none
  let flags := Constants.oWronly ||| Constants.oNonblock |||
    Constants.oCloexec ||| Constants.oNoctty
  pure (← Native.openRaw "/proc/self/fd/2" flags 0).toOption

/-- Scope droppable diagnostics to the supervisor, including credential teardown. -/
def runSupervisor (options : SupervisorOptions) : IO UInt32 := do
  let stderr ← IO.getStderr
  let writer ← openDiagnostic stderr
  let write := fun (bytes : ByteArray) => do
    if let some descriptor := writer then
      discard <| Native.writeRaw descriptor bytes 0 bytes.size.toUSize
  let diagnostics := { stderr with
    write
    putStr := fun text => write text.toUTF8
    flush := pure () }
  try
    IO.withStderr diagnostics (runSupervisorCore options)
  finally
    if let some descriptor := writer then closeQuietly descriptor

end ProcessGuard
