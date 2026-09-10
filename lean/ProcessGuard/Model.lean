module

public import ProcessGuard.Constants

public section

/-! Pure domain types shared by argument parsing and the native supervisor. -/

namespace ProcessGuard

/-- A non-empty argv, represented separately from process-launch effects. -/
structure Command where
  executable : String
  arguments : Array String := #[]
deriving BEq, Repr

namespace Command

def ofList? : List String → Option Command
  | [] => none
  | executable :: arguments => some { executable, arguments := arguments.toArray }

def toArray (command : Command) : Array String :=
  #[command.executable] ++ command.arguments

end Command

/--
A process-group identifier accepted by the control protocol.

The constructor is private so every value is in the portable POSIX range
`2 .. INT_MAX`. Native code can inspect `value` without validating it again.
-/
structure ProcessGroupId where
  private mk ::
  value : UInt32
deriving BEq, DecidableEq, Repr

namespace ProcessGroupId

/-- The generated Boolean equality agrees with propositional equality. -/
instance : LawfulBEq ProcessGroupId where
  eq_of_beq := by
    intro left right equal
    rcases left with ⟨left⟩
    rcases right with ⟨right⟩
    change (left == right) = true at equal
    have valuesEqual : left = right := eq_of_beq equal
    cases valuesEqual
    rfl
  rfl := by
    intro processGroup
    rcases processGroup with ⟨value⟩
    change (value == value) = true
    exact beq_self_eq_true value

def ofNat? (value : Nat) : Option ProcessGroupId :=
  if 2 ≤ value ∧ value ≤ intMax then
    some (.mk (UInt32.ofNat value))
  else
    none

def toNat (processGroup : ProcessGroupId) : Nat :=
  processGroup.value.toNat

instance : ToString ProcessGroupId where
  toString processGroup := toString processGroup.value

end ProcessGroupId

/--
An opaque identifier for one guard-owned process-group registration.

Tokens are allocated monotonically and never reused within one guard
generation.  The private constructor prevents clients from manufacturing a
token from a reusable PID/PGID; only a successful `REGISTER` response creates
one on the daemon side.
-/
structure RegistrationToken where
  private mk ::
  value : UInt32
deriving BEq, DecidableEq, Repr

namespace RegistrationToken

instance : LawfulBEq RegistrationToken where
  eq_of_beq := by
    intro left right equal
    rcases left with ⟨left⟩
    rcases right with ⟨right⟩
    change (left == right) = true at equal
    have valuesEqual : left = right := eq_of_beq equal
    cases valuesEqual
    rfl
  rfl := by
    intro token
    rcases token with ⟨value⟩
    change (value == value) = true
    exact beq_self_eq_true value

def ofNat? (value : Nat) : Option RegistrationToken :=
  if 1 ≤ value ∧ value ≤ intMax then
    some (.mk (UInt32.ofNat value))
  else
    none

def toNat (token : RegistrationToken) : Nat := token.value.toNat

/-- Parsing a valid registration token preserves its numeric value. -/
theorem toNat_of_created (value : Nat) (token : RegistrationToken)
    (created : ofNat? value = some token) : token.toNat = value := by
  unfold ofNat? at created
  split at created <;> try contradiction
  rename_i bounds
  cases created
  simp only [toNat, UInt32.ofNat, UInt32.toNat,
    BitVec.ofNat, BitVec.toNat, Fin.Internal.ofNat]
  rw [Nat.mod_eq_of_lt]
  simp [intMax] at bounds
  omega

/-- Every accepted registration number is within the protocol range. -/
theorem bounds_of_created (value : Nat) (token : RegistrationToken)
    (created : ofNat? value = some token) : 1 ≤ value ∧ value ≤ intMax := by
  unfold ofNat? at created
  split at created <;> simp_all

/-- Rejection is exactly failure of the protocol's numeric bounds. -/
theorem ofNat?_eq_none_iff (value : Nat) :
    ofNat? value = none ↔ ¬ (1 ≤ value ∧ value ≤ intMax) := by
  simp [ofNat?]

instance : ToString RegistrationToken where
  toString token := toString token.value

end RegistrationToken

/-- A retained pidfd cannot authorize signaling until confirmation. -/
inductive RegistrationPhase where
  | tentative
  | confirmed
deriving BEq, DecidableEq, Repr

/--
One exact process-group identity retained by the guard.

`leaderHandle` is an opaque native pidfd number.  It is deliberately not part
of the control protocol: only `token` crosses the daemon/guard boundary after
registration.  Runtime code constructs this value only after `pidfd_open`
and a process-group-scoped signal-zero validation both succeed.
-/
structure BoundProcessGroup where
  token : RegistrationToken
  processGroup : ProcessGroupId
  leaderHandle : UInt32
  phase : RegistrationPhase := .tentative
deriving BEq, DecidableEq, Repr

inductive ManagedSignal where
  | term
  | kill
deriving BEq, DecidableEq, Repr

namespace ManagedSignal

def render : ManagedSignal → String
  | .term => "TERM"
  | .kill => "KILL"

instance : ToString ManagedSignal where
  toString := render

end ManagedSignal

/-- Validated options for the long-lived supervisor mode. -/
structure SupervisorOptions where
  credentialDirectory : String
  command : Command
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
deriving BEq, Repr

namespace SupervisorOptions

/-- Construct the common case while inheriting every supervisor default. -/
def withDefaults (credentialDirectory : String) (command : Command) : SupervisorOptions :=
  { credentialDirectory, command }

end SupervisorOptions

/-- Validated options for the short-lived managed-child host mode. -/
structure ChildHostOptions where
  readyFile : String
  command : Command
  startupTimeoutMs : Nat := defaultTermTimeoutMs
deriving BEq, Repr

namespace ChildHostOptions

/-- Construct the common case while inheriting the child-host startup default. -/
def withDefaults (readyFile : String) (command : Command) : ChildHostOptions :=
  { readyFile, command }

end ChildHostOptions

inductive InvocationMode where
  | supervisor
  | childHost
deriving BEq, DecidableEq, Repr

namespace InvocationMode

def render : InvocationMode → String
  | .supervisor => "supervisor"
  | .childHost => "child-host"

instance : ToString InvocationMode where
  toString := render

end InvocationMode

/-- The pure result of inspecting argv. Help never starts either runtime mode. -/
inductive Invocation where
  | help (mode : InvocationMode)
  | supervisor (options : SupervisorOptions)
  | childHost (options : ChildHostOptions)
deriving BEq, Repr

namespace Invocation

def mode : Invocation → InvocationMode
  | .help mode => mode
  | .supervisor _ => .supervisor
  | .childHost _ => .childHost

end Invocation

structure ParseError where
  mode : InvocationMode
  message : String
deriving BEq, Repr

namespace ParseError

def render (error : ParseError) : String := error.message

instance : ToString ParseError where
  toString := render

end ParseError

end ProcessGuard
