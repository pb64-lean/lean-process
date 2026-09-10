module

@[expose] public section

/-!
Constants shared by the pure process-guard model and its native runtime.

Parsing, framing, and registration use these shared limits.
-/

namespace ProcessGuard

def defaultControlFd : Nat := 0
def defaultBootstrapFd : Nat := 0

def defaultControlRequestTimeoutMs : Nat := 5_000
def defaultStartupHeartbeatTimeoutMs : Nat := 70_000
def defaultHeartbeatTimeoutMs : Nat := 30_000
def defaultTermTimeoutMs : Nat := 5_000
def defaultKillTimeoutMs : Nat := 5_000
def maxTimeoutMs : Nat := 600_000

/-- `INT_MAX` on supported platforms. -/
def intMax : Nat := 2_147_483_647

def maxBootstrapBytes : Nat := 64 * 1_024
def controlBufferSize : Nat := 4_096
def pollIntervalMs : Nat := 50
def eofExitCode : Nat := 70
def maxCredentialCleanupEntries : Nat := 4_096
def maxCredentialCleanupErrorLogs : Nat := 16
def childHostGateByte : UInt8 := 1
def childHostGateFailureExitCode : Nat := 125

/-- Hard upper bound on retained process-group registrations. -/
def maxRegisteredGroups : Nat := 4_096

/--
Descriptors reserved for the guard runtime in addition to one retained pidfd
per registry entry.  This covers inherited stdio/bootstrap descriptors,
credential and lifetime capabilities, both control-socket endpoints, the
daemon pidfd, and Lean/runtime bookkeeping with explicit spare capacity.
-/
def supervisorDescriptorHeadroom : Nat := 64
def requiredSupervisorOpenFileLimit : Nat :=
  maxRegisteredGroups + supervisorDescriptorHeadroom

/--
Bound the startup `/proc/self/fd` inventory. A process already carrying more
descriptors than the complete registration table is outside the supported
launch contract; the preflight rejects that footprint instead of accepting a
truncated count.
-/
def maxDescriptorPreflightEntries : Nat := maxRegisteredGroups

/-- Additional soft-limit capacity required above the observed open set. -/
def requiredOpenFileCapacity (currentlyOpen : Nat) : Nat :=
  currentlyOpen + requiredSupervisorOpenFileLimit

theorem supervisorOpenFileLimitCoversRegistry :
    maxRegisteredGroups < requiredSupervisorOpenFileLimit := by
  decide

theorem requiredOpenFileCapacityCoversObservedAndRegistry
    (currentlyOpen : Nat) :
    currentlyOpen + maxRegisteredGroups <
      requiredOpenFileCapacity currentlyOpen := by
  simp [requiredOpenFileCapacity, requiredSupervisorOpenFileLimit,
    supervisorDescriptorHeadroom]

def controlFdEnvironmentVariable : String := "PROCESS_GUARD_FD"
def protocolEnvironmentVariable : String := "PROCESS_GUARD_PROTOCOL"
/-!
Protocol 2 uses staged, opaque process-group registrations. `REGISTER` is
non-signaling until `CONFIRM`, and every later operation addresses the returned
token rather than a PID/PGID.
-/
def protocolVersion : String := "2"
/-- The child-host ready-file/gate contract is independent of guard control v2. -/
def childHostProtocolVersion : String := "1"
def defaultBootstrapFileName : String := "bootstrap"

/-- A bounded single path component, suitable for descriptor-relative opens. -/
def validBootstrapFileName (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." && name.toUTF8.size ≤ 255 &&
    !name.toUTF8.data.any (fun byte => byte == 0 || byte == 47)

end ProcessGuard
