module

public import ProcessGuard.Credentials
public import ProcessGuard.Posix
public import ProcessGuard.Protocol
public import ProcessGuard.Registry
public import ProcessGuard.SupervisorInvariants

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

private structure SupervisorState where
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

private structure Stop where
  reason : StopReason
  state : SupervisorState

private inductive ControlResult where
  | continue (state : SupervisorState)
  | fatal (state : SupervisorState)

private inductive ConsumeResult where
  | consumed (state : SupervisorState)
  | eof (state : SupervisorState)
  | fatal (state : SupervisorState)

private def sendResponse
    (state : SupervisorState) (response : Response) : IO Bool := do
  match ← Posix.writeAll state.controlFd response.encode with
  | .ok () => pure true
  | .error _ => pure false

private def respond
    (state : SupervisorState) (response : Response) : IO ControlResult := do
  if ← sendResponse state response then
    pure (.continue state)
  else
    pure (.fatal state)

private def reject (state : SupervisorState) (error : Errno) : IO ControlResult :=
  respond state (.error error.toNat)

private def processGroupForbidden
    (state : SupervisorState) (group : ProcessGroupId) : Bool :=
  state.registrations.isForbidden group

private def rejectOwnershipError
    (state : SupervisorState) : OwnershipError → IO ControlResult
  | .forbidden => reject state Errno.permissionDenied
  | .registry .full => reject state Errno.noSpace
  | .registry .notFound => reject state Errno.notFound
  | .registry .duplicate => reject state Errno.alreadyExists

private def rejectRegistrationInventoryError
    (state : SupervisorState) : RegistrationInventoryError → IO ControlResult
  | .tokenExhausted => reject state Errno.overflow
  | .ownership error => rejectOwnershipError state error

private def handleRegister
    (state : SupervisorState) (group : ProcessGroupId) : IO ControlResult := do
  if processGroupForbidden state group then
    reject state Errno.permissionDenied
  else if state.registrations.containsGroup group then
    reject state Errno.alreadyExists
  else
    -- Reject an exhausted frontier before acquiring a pidfd. `register`
    -- reconstructs the same token under the inventory's private proof state.
    match state.registrations.nextToken? with
    | none => reject state Errno.overflow
    | some _ =>
        match ← Posix.openProcessGroupLeader group.value with
        | .error error => reject state error
        | .ok leaderHandle =>
            match state.registrations.register group leaderHandle with
            | .error error =>
                closeQuietly leaderHandle
                rejectRegistrationInventoryError state error
            | .ok (token, registrations) =>
                respond { state with registrations } (.registered token)

private def handleConfirm
    (state : SupervisorState) (token : RegistrationToken) : IO ControlResult := do
  match state.registrations.findToken? token with
  | none => reject state Errno.notFound
  | some entry =>
      match entry.phase with
      | .confirmed => respond state .ok
      | .tentative =>
          match state.registrations.confirm token with
          | .error error => rejectOwnershipError state error
          | .ok registrations => respond { state with registrations } .ok

private inductive RemoveCloseResult where
  | ok (state : SupervisorState)
  | closeFailed (state : SupervisorState)
  | error (error : OwnershipError)

private def removeAndClose
    (state : SupervisorState) (token : RegistrationToken) :
    IO RemoveCloseResult := do
  match state.registrations.remove token with
  | .error error => pure (.error error)
  | .ok (entry, registrations) =>
      let state := { state with registrations }
      match ← Posix.close entry.leaderHandle with
      | .ok () => pure (.ok state)
      | .error _ =>
          -- close(2) may consume the fd even when reporting failure.  The
          -- entry is removed before the one allowed close attempt, so this
          -- generation can never act on a reused descriptor number.
          pure (.closeFailed state)

private def handleAbort
    (state : SupervisorState) (token : RegistrationToken) : IO ControlResult := do
  match state.registrations.findToken? token with
  | none => reject state Errno.notFound
  | some entry =>
      match entry.phase with
      | .confirmed => reject state Errno.permissionDenied
      | .tentative =>
          match ← removeAndClose state token with
          | .ok state => respond state .ok
          | .closeFailed state => pure (.fatal state)
          | .error error => rejectOwnershipError state error

private def handleSignal
    (state : SupervisorState)
    (token : RegistrationToken)
    (signal : ManagedSignal) : IO ControlResult := do
  match state.registrations.findToken? token with
  | none => reject state Errno.notFound
  | some entry =>
      match entry.phase with
      | .tentative => reject state Errno.permissionDenied
      | .confirmed =>
          let nativeSignal := match signal with
            | .term => GroupSignal.term
            | .kill => GroupSignal.kill
          match ← Posix.signalPidfdGroup entry.leaderHandle nativeSignal with
          | .ok () => respond state .ok
          | .error error =>
              if error == Errno.noSuchProcess then respond state .ok
              else reject state error

private def handleRelease
    (state : SupervisorState) (token : RegistrationToken) : IO ControlResult := do
  match state.registrations.findToken? token with
  | none => reject state Errno.notFound
  | some entry =>
      match entry.phase with
      | .tentative => reject state Errno.permissionDenied
      | .confirmed =>
          match ← Posix.pidfdGroupIsAlive entry.leaderHandle with
          | .error error => reject state error
          | .ok true => respond state (.release true)
          | .ok false =>
              match ← removeAndClose state token with
              | .ok state => respond state (.release false)
              | .closeFailed state => pure (.fatal state)
              | .error error => rejectOwnershipError state error

private def handleRequest
    (state : SupervisorState) (request : Request) : IO ControlResult := do
  match request with
  | .ping =>
      match ← Posix.monotonicMilliseconds with
      | .error _ => pure (.fatal state)
      | .ok now =>
          match state.heartbeat.renew now with
          | .error _ => pure (.fatal state)
          | .ok heartbeat =>
              if !(← sendResponse state .ok) then
                pure (.fatal state)
              else
                pure (.continue { state with heartbeat })
  | .register group => handleRegister state group
  | .confirm token => handleConfirm state token
  | .abort token => handleAbort state token
  | .signal token signal => handleSignal state token signal
  | .release token => handleRelease state token

private def handleFrame
    (state : SupervisorState) (frame : ByteArray) : IO ControlResult := do
  match parseRequestBytes frame with
  | .error _ => reject state Errno.invalidArgument
  | .ok request => handleRequest state request

private partial def handleFrames
    (frames : Array ByteArray) (index : Nat) (state : SupervisorState) :
    IO ControlResult := do
  match frames[index]? with
  | some frame =>
    match ← handleFrame state frame with
    | .fatal state => pure (.fatal state)
    | .continue state => handleFrames frames (index + 1) state
  | none => pure (.continue state)

private def consumeControl (state : SupervisorState) : IO ConsumeResult := do
  let remaining := controlBufferSize - state.framer.pendingSize
  if remaining == 0 then
    discard <| sendResponse state (.error Errno.messageTooLarge.toNat)
    pure (.fatal state)
  else
    match ← Posix.read state.controlFd (natToUInt32 remaining) with
    | .error error =>
        if error == Errno.interrupted then
          pure (.consumed state)
        else
          pure (.fatal state)
    | .ok bytes =>
        if bytes.isEmpty then
          pure (.eof state)
        else
          let fed := state.framer.feed bytes
          let state := { state with framer := fed.framer }
          match ← handleFrames fed.frames 0 state with
          | .fatal state => pure (.fatal state)
          | .continue state =>
              match fed.error with
              | none => pure (.consumed state)
              | some .frameTooLarge =>
                  discard <| sendResponse state (.error Errno.messageTooLarge.toNat)
                  pure (.fatal state)
              | some .embeddedNul =>
                  discard <| sendResponse state (.error Errno.invalidArgument.toNat)
                  pure (.fatal state)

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

private partial def superviseLoop (state : SupervisorState) : IO Stop := do
  let signal ← Posix.caughtSignal
  if signal != 0 then
    pure { reason := .signal signal, state }
  else
    match ← reapDaemon state with
    | .error _ => pure { reason := .internalError, state }
    | .ok (true, state) => pure { reason := .daemonExit, state }
    | .ok (false, state) =>
        let (retirement, state) ← inspectRetirement state
        match retirement with
        | some reason => pure { reason, state }
        | none =>
            match ← heartbeatPollTimeout state with
            | .error _ => pure { reason := .internalError, state }
            | .ok (pollTimeout, deadlineReached) =>
                let deadlineBeforePoll := state.heartbeat.deadlineMs
                match ← Posix.pollOne state.controlFd pollTimeout with
                | .error error =>
                    if error == Errno.interrupted then
                      superviseLoop state
                    else
                      pure { reason := .internalError, state }
                | .ok events =>
                    if !events.readable && !events.hangup &&
                        !events.error && !events.invalid then
                      if deadlineReached then
                        pure { reason := .heartbeatTimeout, state }
                      else
                        superviseLoop state
                    else if events.error || events.invalid then
                      pure { reason := .protocolError, state }
                    else if events.readable || events.hangup then
                      match ← consumeControl state with
                      | .fatal state => pure { reason := .protocolError, state }
                      | .eof state =>
                          match ← daemonExitAfterEof 5 state with
                          | .error _ => pure { reason := .internalError, state }
                          | .ok (some state) => pure { reason := .daemonExit, state }
                          | .ok none => pure { reason := .controlEof, state }
                      | .consumed state =>
                          if deadlineReached &&
                              state.heartbeat.deadlineMs == deadlineBeforePoll then
                            pure { reason := .heartbeatTimeout, state }
                          else
                            superviseLoop state
                    else
                      superviseLoop state

private def supervise
    (state : SupervisorState) (startupTimeoutMs : UInt64) : IO Stop := do
  match ← Posix.monotonicMilliseconds with
  | .error _ => pure { reason := .internalError, state }
  | .ok started =>
      match state.heartbeat.beginStartup started startupTimeoutMs with
      | .error _ => pure { reason := .internalError, state }
      | .ok heartbeat => superviseLoop { state with heartbeat }

private def allTargetsGone (state : SupervisorState) : IO Bool := do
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
    signalOnePidfdGroup "registered group" entry.processGroup.value
      entry.leaderHandle signal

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
After the bounded KILL diagnostic threshold, exact custody remains live until
every pidfd group is definitively absent.  Probe errors are uncertainty, never
absence; retaining the pidfds and lifetime lock is the fail-closed result.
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
  let state ← if ← allTargetsGone state then
      pure state
    else
      bestEffortError
        "process-guard: targets remain live or uncertain after KILL deadline; retaining exact custody"
      retainTargetsUntilGone state
  match ← reapDaemon state with
  | .ok (_, state) => pure state
  | .error _ => pure state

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
  clearRuntimeCredentials credentialDirectory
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
                      let initial : SupervisorState := {
                        daemonPid
                        daemonGroupHandle
                        controlFd := sockets.guard
                        heartbeat := .configured (natToUInt64 options.heartbeatTimeoutMs)
                        retireRequest := options.retireRequest
                        operationLeases := options.operationLeases
                        registrations := .empty guardPgid daemonPid
                      }
                      let stop ← supervise initial
                        (natToUInt64 options.startupHeartbeatTimeoutMs)
                      closeQuietly stop.state.controlFd
                      match stopDiagnostic stop.reason with
                      | some diagnostic => bestEffortError diagnostic
                      | none => pure ()
                      closeTentativeGroups stop.state
                      let state ← terminateTargets
                        stop.state options.termTimeoutMs options.killTimeoutMs
                      closeConfirmedGroups state
                      closeQuietly state.daemonGroupHandle
                      releaseGenerationResources credentialDirectory lifetimeLock
                      pure (stopExitCode { stop with state })

/-- Run the long-lived supervisor invocation and return its process exit code. -/
def runSupervisor (options : SupervisorOptions) : IO UInt32 := do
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
              match ← Posix.openPrivateDirectory options.credentialDirectory with
          | .error error =>
              reportErrno "process-guard: could not bind private credential directory" error
              closeQuietly (natToUInt32 options.bootstrapFd)
              pure (natToUInt32 eofExitCode)
          | .ok credentialDirectory =>
              let lifetimeResult : SysResult (Option Fd) ← match options.lifetimeLock with
                | none => pure (Except.ok none)
                | some path => do
                    match ← Posix.acquireLifetimeLock path with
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

end ProcessGuard
