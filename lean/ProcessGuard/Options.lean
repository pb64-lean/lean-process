module

public import ProcessGuard.Model

public section

/-! Effect-free command-line parsing for bounded supervisor configuration. -/

namespace ProcessGuard

def usage (program : String) : InvocationMode → String
  | .supervisor =>
      "usage: " ++ program ++
      " [--control-fd N] [--control-request-timeout-ms N]" ++
      " [--bootstrap-fd N] [--bootstrap-name NAME]" ++
      " [--startup-heartbeat-timeout-ms N] [--heartbeat-timeout-ms N]" ++
      " [--term-timeout-ms N] [--kill-timeout-ms N]" ++
      " [--lifetime-lock PATH] [--retire-request PATH]" ++
      " [--operation-leases PATH] --credential-directory PATH" ++
      " -- command [args...]\n"
  | .childHost =>
      "usage: " ++ program ++
      " child-host --ready-file PATH [--startup-timeout-ms N]" ++
      " -- command [args...]\n"

private def isAsciiWhitespace (character : Char) : Bool :=
  match character.toNat with
  | 9 | 10 | 11 | 12 | 13 | 32 => true
  | _ => false

private def applyBounds
    (minimum maximum : Nat) (candidate : Option Nat) : Option Nat :=
  candidate.bind fun value =>
    if minimum ≤ value ∧ value ≤ maximum then some value else none

private theorem applyBounds_sound
    {minimum maximum value : Nat} {candidate : Option Nat}
    (accepted : applyBounds minimum maximum candidate = some value) :
    minimum ≤ value ∧ value ≤ maximum := by
  cases candidate with
  | none => simp [applyBounds] at accepted
  | some candidate =>
      by_cases bounded : minimum ≤ candidate ∧ candidate ≤ maximum
      · simp [applyBounds, bounded] at accepted
        simpa [accepted] using bounded
      · simp [applyBounds, bounded] at accepted

/--
Parse the non-negative portion of `strtol(text, _, 10)` within explicit bounds.

ASCII leading whitespace and either sign are accepted, while trailing
whitespace and every non-decimal suffix are rejected. Since the result type is
`Nat`, a negative spelling is valid only when its magnitude is zero; this is
the observable `strtol` behavior for all ranges used by the guard.
-/
def parseBoundedNat (text : String) (minimum maximum : Nat) : Option Nat :=
  if maximum < minimum then
    none
  else
    let characters := text.toList.dropWhile isAsciiWhitespace
    let (negative, digits) :=
      match characters with
      | '+' :: rest => (false, rest)
      | '-' :: rest => (true, rest)
      | rest => (false, rest)
    let candidate :=
      match String.ofList digits |>.toNat? with
      | none => none
      | some value =>
          if negative ∧ value ≠ 0 then none else some value
    applyBounds minimum maximum candidate

/-- Every successfully parsed value satisfies the caller's declared range. -/
theorem parseBoundedNat_sound
    {text : String} {minimum maximum value : Nat}
    (parsed : parseBoundedNat text minimum maximum = some value) :
    minimum ≤ value ∧ value ≤ maximum := by
  unfold parseBoundedNat at parsed
  split at parsed
  · contradiction
  · exact applyBounds_sound parsed

private structure SupervisorDraft where
  controlFd : Nat := defaultControlFd
  bootstrapFd : Nat := defaultBootstrapFd
  bootstrapName : String := defaultBootstrapFileName
  controlRequestTimeoutMs : Nat := defaultControlRequestTimeoutMs
  startupHeartbeatTimeoutMs : Nat := defaultStartupHeartbeatTimeoutMs
  heartbeatTimeoutMs : Nat := defaultHeartbeatTimeoutMs
  termTimeoutMs : Nat := defaultTermTimeoutMs
  killTimeoutMs : Nat := defaultKillTimeoutMs
  lifetimeLock : Option String := none
  retireRequest : Option String := none
  operationLeases : Option String := none
  credentialDirectory : Option String := none

private structure ChildHostDraft where
  readyFile : Option String := none
  startupTimeoutMs : Nat := defaultTermTimeoutMs

private def parseFailure (mode : InvocationMode) (message : String) :
    Except ParseError α :=
  .error { mode, message }

private def finishSupervisor
    (draft : SupervisorDraft) (arguments : List String) : Except ParseError Invocation := do
  let command ← match Command.ofList? arguments with
    | some command => pure command
    | none => parseFailure .supervisor "a command is required"
  if draft.retireRequest.isSome != draft.operationLeases.isSome then
    parseFailure .supervisor
      "--retire-request and --operation-leases must be used together"
  else
    let credentialDirectory ← match draft.credentialDirectory with
      | some path => pure path
      | none => parseFailure .supervisor "--credential-directory is required"
    -- Reject explicit overlap here. The supervisor also checks the opened
    -- directories by identity before creating the lock, including relative paths.
    if let some path := draft.lifetimeLock then
      let directory := if credentialDirectory.endsWith "/" then credentialDirectory
        else credentialDirectory ++ "/"
      if path == credentialDirectory || path.startsWith directory then
        parseFailure .supervisor "--lifetime-lock must be outside --credential-directory"
    pure (.supervisor {
      credentialDirectory
      command
      controlFd := draft.controlFd
      bootstrapFd := draft.bootstrapFd
      bootstrapName := draft.bootstrapName
      controlRequestTimeoutMs := draft.controlRequestTimeoutMs
      startupHeartbeatTimeoutMs := draft.startupHeartbeatTimeoutMs
      heartbeatTimeoutMs := draft.heartbeatTimeoutMs
      termTimeoutMs := draft.termTimeoutMs
      killTimeoutMs := draft.killTimeoutMs
      lifetimeLock := draft.lifetimeLock
      retireRequest := draft.retireRequest
      operationLeases := draft.operationLeases
    })

private def parseSupervisorPath
    (draft : SupervisorDraft) (option value : String) : Except ParseError SupervisorDraft := do
  if value.isEmpty then
    parseFailure .supervisor (option ++ " requires a path")
  else if option != "--lifetime-lock" ∧ !value.startsWith "/" then
    parseFailure .supervisor (option ++ " path must be absolute")
  else
    match option with
    | "--lifetime-lock" => pure { draft with lifetimeLock := some value }
    | "--retire-request" => pure { draft with retireRequest := some value }
    | "--operation-leases" => pure { draft with operationLeases := some value }
    | _ => pure { draft with credentialDirectory := some value }

private def parseSupervisorNumber
    (draft : SupervisorDraft) (option value : String) : Except ParseError SupervisorDraft := do
  if option = "--control-fd" ∨ option = "--bootstrap-fd" then
    let parsed ← match parseBoundedNat value 0 intMax with
      | some parsed => pure parsed
      | none => parseFailure .supervisor ("invalid file descriptor: " ++ value)
    if option = "--control-fd" then
      pure { draft with controlFd := parsed }
    else
      pure { draft with bootstrapFd := parsed }
  else
    let parsed ← match parseBoundedNat value 1 maxTimeoutMs with
      | some parsed => pure parsed
      | none => parseFailure .supervisor ("invalid timeout: " ++ value)
    match option with
    | "--control-request-timeout-ms" =>
        pure { draft with controlRequestTimeoutMs := parsed }
    | "--startup-heartbeat-timeout-ms" =>
        pure { draft with startupHeartbeatTimeoutMs := parsed }
    | "--heartbeat-timeout-ms" =>
        pure { draft with heartbeatTimeoutMs := parsed }
    | "--term-timeout-ms" => pure { draft with termTimeoutMs := parsed }
    | _ => pure { draft with killTimeoutMs := parsed }

private def isSupervisorPathOption (option : String) : Bool :=
  option = "--lifetime-lock" ||
  option = "--retire-request" ||
  option = "--operation-leases" ||
  option = "--credential-directory"

private def isSupervisorNumberOption (option : String) : Bool :=
  option = "--control-fd" ||
  option = "--bootstrap-fd" ||
  option = "--control-request-timeout-ms" ||
  option = "--startup-heartbeat-timeout-ms" ||
  option = "--heartbeat-timeout-ms" ||
  option = "--term-timeout-ms" ||
  option = "--kill-timeout-ms"

private def parseSupervisorLoop
    (draft : SupervisorDraft) : List String → Except ParseError Invocation
  | [] => parseFailure .supervisor "a command is required"
  | "--" :: command => finishSupervisor draft command
  | "--help" :: _ => pure (.help .supervisor)
  | option :: rest => do
      if option == "--bootstrap-name" then
        match rest with
        | [] => parseFailure .supervisor "--bootstrap-name requires a name"
        | value :: remaining =>
            if validBootstrapFileName value then
              parseSupervisorLoop { draft with bootstrapName := value } remaining
            else
              parseFailure .supervisor "--bootstrap-name requires a single bounded filename"
      else if isSupervisorPathOption option then
        match rest with
        | [] => parseFailure .supervisor (option ++ " requires a path")
        | value :: remaining =>
            let updated ← parseSupervisorPath draft option value
            parseSupervisorLoop updated remaining
      else if isSupervisorNumberOption option then
        match rest with
        | [] => parseFailure .supervisor (option ++ " requires a value")
        | value :: remaining =>
            let updated ← parseSupervisorNumber draft option value
            parseSupervisorLoop updated remaining
      else
        parseFailure .supervisor ("unknown option: " ++ option)

private def finishChildHost
    (draft : ChildHostDraft) (arguments : List String) : Except ParseError Invocation := do
  let readyFile ← match draft.readyFile with
    | some path => pure path
    | none => parseFailure .childHost "--ready-file is required"
  let command ← match Command.ofList? arguments with
    | some command => pure command
    | none => parseFailure .childHost "a child command is required"
  pure (.childHost {
    readyFile
    command
    startupTimeoutMs := draft.startupTimeoutMs
  })

private def parseChildHostLoop
    (draft : ChildHostDraft) : List String → Except ParseError Invocation
  | [] => finishChildHost draft []
  | "--" :: command => finishChildHost draft command
  | option :: rest => do
      if option = "--ready-file" ∨ option = "--startup-timeout-ms" then
        match rest with
        | [] => parseFailure .childHost (option ++ " requires a value")
        | value :: remaining =>
            if option = "--ready-file" then
              if !value.startsWith "/" then
                parseFailure .childHost "ready file must be an absolute path"
              else
                parseChildHostLoop { draft with readyFile := some value } remaining
            else
              let parsed ← match parseBoundedNat value 1 maxTimeoutMs with
                | some parsed => pure parsed
                | none =>
                    parseFailure .childHost ("invalid startup timeout: " ++ value)
              parseChildHostLoop { draft with startupTimeoutMs := parsed } remaining
      else
        parseFailure .childHost ("unknown child-host option: " ++ option)

/--
Parse arguments excluding argv[0]. A leading `child-host` selects that mode;
all other argv are interpreted as supervisor arguments.
Only supervisor mode recognizes `--help`.
-/
def parseInvocation (arguments : List String) : Except ParseError Invocation :=
  match arguments with
  | "child-host" :: rest => parseChildHostLoop {} rest
  | rest => parseSupervisorLoop {} rest

end ProcessGuard
