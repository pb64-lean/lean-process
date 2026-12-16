module

public import ProcessGuard.Constants
public import ProcessGuard.Posix.Constants
public import ProcessGuard.Posix.Native
public import ProcessGuard.Signals
public import Std.Internal.UV.System
public import Process.Effect

public section

/-!
# Lean-owned POSIX process-guard policy

The externs in `ProcessGuard.Posix.Native` each cover one operation. Lean
owns validation, retries, transactions, classification, and cleanup.
-/

namespace ProcessGuard.Posix

namespace Errno

def interrupted : Errno := Constants.eintr
def permissionDenied : Errno := Constants.eperm
def accessDenied : Errno := Constants.eacces
def noSuchProcess : Errno := Constants.esrch
def notFound : Errno := Constants.enoent
def badDescriptor : Errno := Constants.ebadf
def noChild : Errno := Constants.echild
def tryAgain : Errno := Constants.eagain
def wouldBlock : Errno := Constants.ewouldblock
def alreadyExists : Errno := Constants.eexist
def invalidArgument : Errno := Constants.einval
def noSpace : Errno := Constants.enospc
def messageTooLarge : Errno := Constants.emsgsize
def overflow : Errno := Constants.eoverflow
def io : Errno := Constants.eio
def fileTooLarge : Errno := Constants.efbig
def timedOut : Errno := Constants.etimedout
def brokenPipe : Errno := Constants.epipe
def readOnlyFileSystem : Errno := Constants.erofs
def protocol : Errno := Constants.eproto

end Errno

def programName : IO String := Native.programNameRaw

def strerror (error : Errno) : String :=
  let message := Native.strerrorRaw error
  if message.isEmpty then "unknown error" else message

private def validCInt (value : UInt32) : Bool := value <= Constants.cIntMax

private def validateFd (descriptor : Fd) : SysResult Unit :=
  if validCInt descriptor then .ok () else .error Errno.invalidArgument

private def validatePid (pid : Pid) : SysResult Unit :=
  if validCInt pid then .ok () else .error Errno.invalidArgument

private def containsNul (value : String) : Bool :=
  value.toUTF8.data.any (fun byte => byte == 0)

private def validCString (value : String) : Bool := !containsNul value

private def errnoOfIOError : IO.Error → Errno
  | .alreadyExists _ code _
  | .otherError code _
  | .resourceBusy code _
  | .resourceVanished code _
  | .unsupportedOperation code _
  | .hardwareFault code _
  | .unsatisfiedConstraints code _
  | .illegalOperation code _
  | .protocolError code _
  | .timeExpired code _
  | .invalidArgument _ code _
  | .permissionDenied _ code _
  | .resourceExhausted _ code _
  | .inappropriateType _ code _
  | .noSuchThing _ code _ => if code == 0 then Errno.io else code
  | .interrupted _ code _
  | .noFileOrDirectory _ code _ => if code == 0 then Errno.io else code
  | .unexpectedEof
  | .userError _ => Errno.io

private def closeIgnoringErrors (descriptor : Fd) : IO Unit := do
  discard <| Native.closeRaw descriptor

private def closeThenError (descriptor : Fd) (error : Errno) : IO (SysResult α) := do
  closeIgnoringErrors descriptor
  pure (.error error)

def setPrivateUmask : IO Unit := do
  discard <| Native.umaskRaw Constants.privateUmask

/-- Read the process soft/hard open-descriptor limits as one raw operation. -/
def getOpenFileLimit : IO (SysResult (UInt64 × UInt64)) :=
  Native.getrlimitRaw Constants.rlimitNofile

/-- Replace the process soft/hard open-descriptor limits as one raw operation. -/
def setOpenFileLimit (soft hard : UInt64) : IO (SysResult Unit) :=
  if hard < soft then pure (.error Errno.invalidArgument)
  else Native.setrlimitRaw Constants.rlimitNofile soft hard

def installSignalHandlers : IO (SysResult Unit) := Signals.install

/--
Reset inherited SIGCHLD ignore/SA_NOCLDWAIT policy in the parent guard. Without
this, a daemon may be auto-reaped before its exact post-spawn pidfd bind.
-/
def resetChildSignalDisposition : IO (SysResult Unit) :=
  Native.signalDefaultRaw Constants.signalChild

def caughtSignal : IO UInt32 := Signals.caught

def getpid : IO Pid := IO.Process.getPID

def getpgrp : IO Pgid := Native.getpgrpRaw

def getsid (pid : Pid) : IO (SysResult Pid) := do
  match validatePid pid with
  | .error error => pure (.error error)
  | .ok () => Native.getsidRaw pid

def setsid : IO (SysResult Pid) := Native.setsidRaw

def setpgid (pid : Pid) (group : Pgid) : IO (SysResult Unit) := do
  match validatePid pid with
  | .error error => pure (.error error)
  | .ok () =>
      match validatePid group with
      | .error error => pure (.error error)
      | .ok () => Native.setpgidRaw pid group

def getpgid (pid : Pid) : IO (SysResult Pgid) := do
  match validatePid pid with
  | .error error => pure (.error error)
  | .ok () => Native.getpgidRaw pid

private def negativeGroup (group : Pgid) : SysResult Int32 :=
  if group <= 1 || !validCInt group then
    .error Errno.invalidArgument
  else
    .ok (-(Int32.ofNat group.toNat))

/-- `EPERM` means the group exists; `ESRCH` means it does not. -/
def groupIsAlive (group : Pgid) : IO (SysResult Bool) := do
  if group <= 1 then
    pure (.ok false)
  else
    match negativeGroup group with
    | .error error => pure (.error error)
    | .ok target =>
        match ← Native.killRaw target 0 with
        | .ok () => pure (.ok true)
        | .error error =>
            if error == Errno.permissionDenied then pure (.ok true)
            else if error == Errno.noSuchProcess then pure (.ok false)
            else pure (.error error)

inductive GroupSignal where
  | term
  | kill
  deriving Repr, BEq

def signalGroup (group : Pgid) (signal : GroupSignal) : IO (SysResult Unit) := do
  match negativeGroup group with
  | .error error => pure (.error error)
  | .ok target =>
      let number := match signal with
        | .term => Constants.signalTerminate
        | .kill => Constants.signalKill
      Native.killRaw target number

/-- Signal one positive, currently-owned process PID (never a process group). -/
def signalProcess (pid : Pid) (signal : GroupSignal) : IO (SysResult Unit) := do
  match validatePid pid with
  | .error error => pure (.error error)
  | .ok () =>
      if pid ≤ 1 then pure (.error Errno.invalidArgument)
      else
        let number := match signal with
          | .term => Constants.signalTerminate
          | .kill => Constants.signalKill
        Native.killRaw (Int32.ofNat pid.toNat) number

namespace PidfdEffects

open Process.Effect

inductive Operation : Type → Type where
  | open (pid : Pid) : Operation (SysResult Fd)
  | pollExit (descriptor : Fd) : Operation (SysResult UInt32)
  | send (descriptor : Fd) (signal : Int32) (flags : UInt32) : Operation (SysResult Unit)
  | close (descriptor : Fd) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .open pid => Native.pidfdOpenRaw pid Constants.pidfdOpenFlags
  | _, .pollExit descriptor => Native.pollRaw descriptor (Int32.ofNat Constants.pollIn.toNat) 0
  | _, .send descriptor signal flags => Native.pidfdSendSignalRaw descriptor signal flags
  | _, .close descriptor => Native.closeRaw descriptor

/-- Linux pidfds become readable on exit. A failed poll grants no exit evidence. -/
def leaderExited (result : SysResult UInt32) : SysResult Bool :=
  match result with
  | .error error => .error error
  | .ok events =>
      if (events &&& (Constants.pollError ||| Constants.pollInvalid)) != 0 then .error Errno.io
      else .ok ((events &&& Constants.pollIn) != 0)

/--
A leader can leave its original group, then recreate it. Observe exit on its
pidfd first, then probe the original group through the same retained pidfd.
-/
def probe (descriptor : Fd) : Program Operation (SysResult Bool) :=
  match validateFd descriptor with
  | .error error => .done (.error error)
  | .ok () => .call (.pollExit descriptor) fun polled =>
      match leaderExited polled with
      | .error error => .done (.error error)
      | .ok false => .done (.ok true)
      | .ok true => .call (.send descriptor 0 Constants.pidfdSignalProcessGroup) fun result =>
          .done (match result with
            | .ok () => .ok true
            | .error error => if error == Errno.noSuchProcess then .ok false else .error error)

def signalNumber : GroupSignal → Int32
  | .term => Constants.signalTerminate
  | .kill => Constants.signalKill

def signal (descriptor : Fd) (kind : GroupSignal) : Program Operation (SysResult Unit) :=
  match validateFd descriptor with
  | .error error => .done (.error error)
  | .ok () => .call (.send descriptor (signalNumber kind) Constants.pidfdSignalProcessGroup) .done

/-- Absence requires leader exit followed by ESRCH on the exact group. -/
theorem probe_false_exact (descriptor : Fd) (trace : List (Event Operation))
    (execution : Executes (probe descriptor) trace (.ok false)) :
    ∃ polled, leaderExited polled = .ok true ∧
      trace = [⟨_, .pollExit descriptor, polled⟩,
        ⟨_, .send descriptor 0 Constants.pidfdSignalProcessGroup, .error Errno.noSuchProcess⟩] := by
  unfold probe at execution
  split at execution
  · cases execution
  · cases execution with
    | call execution =>
      rename_i tail polled
      dsimp only at execution
      split at execution
      · cases execution
      · cases execution
      · rename_i exited
        cases execution with
        | call execution =>
          rename_i tail result
          cases result with
          | ok value => cases value; cases execution
          | error error =>
            dsimp only at execution
            split at execution
            · rename_i absent
              have same : error = Errno.noSuchProcess := eq_of_beq absent
              cases same
              cases execution
              exact ⟨polled, exited, rfl⟩
            · cases execution

/-- A signal uses the retained descriptor and the process-group flag exactly. -/
theorem signal_invocation_exact (descriptor actualDescriptor : Fd) (kind : GroupSignal)
    (trace : List (Event Operation)) (number : Int32) (flags : UInt32)
    (invocation : Invokes (signal descriptor kind) trace (.send actualDescriptor number flags)) :
    actualDescriptor = descriptor ∧ number = signalNumber kind ∧
      flags = Constants.pidfdSignalProcessGroup ∧ trace = [] := by
  unfold signal at invocation
  split at invocation
  · cases invocation
  · cases invocation with
    | here => exact ⟨rfl, rfl, rfl, rfl⟩
    | step invocation => cases invocation

private def rejectOpened (descriptor : Fd) (error : Errno) :
    Program Operation (SysResult Fd) :=
  .call (.close descriptor) fun _ => .done (.error error)

private def checkOpened (descriptor : Fd) : Program Operation (SysResult Fd) :=
  match validateFd descriptor with
  | .error error => rejectOpened descriptor error
  | .ok () => .call (.send descriptor 0 Constants.pidfdSignalProcessGroup) fun result =>
      match result with
      | .ok () => .done (.ok descriptor)
      | .error error => rejectOpened descriptor error

def openLeader (group : Pgid) : Program Operation (SysResult Fd) :=
  if group ≤ 1 || !validCInt group then .done (.error Errno.invalidArgument)
  else .call (.open group) fun result =>
    match result with
    | .error error => .done (.error error)
    | .ok descriptor => checkOpened descriptor

private theorem rejectOpened_not_success (descriptor : Fd) (error : Errno)
    (trace : List (Event Operation)) (returned : Fd) :
    ¬ Executes (rejectOpened descriptor error) trace (.ok returned) := by
  intro execution
  cases execution with
  | call execution => cases execution

/-- A leader handle is published only after opening and probing that same pidfd. -/
theorem open_success_pinned (group : Pgid) (descriptor : Fd)
    (trace : List (Event Operation))
    (execution : Executes (openLeader group) trace (.ok descriptor)) :
    trace = [⟨_, .open group, .ok descriptor⟩,
      ⟨_, .send descriptor 0 Constants.pidfdSignalProcessGroup, .ok ()⟩] := by
  unfold openLeader at execution
  split at execution
  · cases execution
  · cases execution with
    | call execution =>
      rename_i tail opened
      cases opened with
      | error error => cases execution
      | ok actual =>
        unfold checkOpened at execution
        dsimp only at execution
        split at execution
        · exact False.elim (rejectOpened_not_success _ _ _ _ execution)
        · cases execution with
          | call execution =>
            rename_i tail probed
            cases probed with
            | error error => exact False.elim (rejectOpened_not_success _ _ _ _ execution)
            | ok value => cases value; cases execution; rfl

end PidfdEffects

/--
Report live while the leader is still running or its group exists. Linux resolves the
retained `struct pid` as `PIDTYPE_PGID`; it never performs a numeric PID/PGID
lookup.  Kernels without `PIDFD_SIGNAL_PROCESS_GROUP` return an error and are
never given a `kill(2)` fallback.
-/
def pidfdGroupIsAlive (descriptor : Fd) : IO (SysResult Bool) := do
  pure (← (PidfdEffects.probe descriptor).interpret PidfdEffects.invoke).val

/-- Signal only the exact process group pinned by a retained leader pidfd. -/
def signalPidfdGroup
    (descriptor : Fd) (signal : GroupSignal) : IO (SysResult Unit) := do
  pure (← (PidfdEffects.signal descriptor signal).interpret PidfdEffects.invoke).val

/--
Bind a live process-group leader identity without ever signaling it.

`pidfd_open(group)` pins the process whose PID equals the requested PGID.  A
process-group-scoped signal-zero operation then proves that the same pinned
kernel identity is also a live process group.  A nonleader PID, an exited
leader with no surviving group, and a kernel predating Linux 6.9 are rejected;
the descriptor is closed exactly once on every rejected path.
-/
def openProcessGroupLeader (group : Pgid) : IO (SysResult Fd) := do
  pure (← (PidfdEffects.openLeader group).interpret PidfdEffects.invoke).val

/-!
`close(2)` is a consuming operation on Linux. Once the syscall is invoked for
a valid descriptor number, that number must never be retried: Linux releases
the descriptor-table slot before reporting delayed I/O errors, and `EBADF`
proves that no descriptor occupied it at the syscall boundary. Keep syscall
consumption separate from its diagnostic result so higher-level supervisors
can record custody release even when publication must remain fail-closed.
-/
inductive LinuxCloseConsumption where
  /-- Lean rejected a number that cannot denote a Linux file descriptor. -/
  | notInvoked (error : Errno)
  /-- The native one-shot `close(2)` ran; an optional errno is diagnostic only. -/
  | consumed (diagnostic : Option Errno)
deriving BEq, DecidableEq, Repr

def closeLinuxConsumed (descriptor : Fd) : IO LinuxCloseConsumption := do
  match validateFd descriptor with
  | .error error => pure (.notInvoked error)
  | .ok () =>
      match ← Native.closeRaw descriptor with
      | .ok () => pure (.consumed none)
      | .error error => pure (.consumed (some error))

def close (descriptor : Fd) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => Native.closeRaw descriptor

def seekStart (descriptor : Fd) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => pure ((← Native.lseekRaw descriptor 0 Constants.seekSet).map fun _ => ())

/-- Seek to an exact nonnegative byte offset representable by POSIX `off_t`. -/
def seekAbsolute (descriptor : Fd) (offset : UInt64) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () =>
      if offset > Constants.signedInt64Max then
        pure (.error Errno.overflow)
      else
        pure ((← Native.lseekRaw descriptor (Int64.ofNat offset.toNat)
          Constants.seekSet).map fun _ => ())

/-- Truncate an open regular file to an exact nonnegative byte length. -/
def truncate (descriptor : Fd) (length : UInt64) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () =>
      if length > Constants.signedInt64Max then
        pure (.error Errno.overflow)
      else
        Native.ftruncateRaw descriptor length

/-- Perform exactly one read; callers decide whether to retry `EINTR`. -/
def read (descriptor : Fd) (maximumBytes : UInt32) : IO (SysResult ByteArray) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => Native.readRaw descriptor maximumBytes

/--
Perform one unbuffered `read(2)` through a borrowed Lean file handle.  This is
reserved for interactive process pipes; callers must not mix it with buffered
`IO.FS.Handle` reads on the same handle.
-/
def handleReadSome
    (handle : IO.FS.Handle) (maximumBytes : UInt32) :
    IO (SysResult ByteArray) :=
  if maximumBytes = 0 then pure (.error Errno.invalidArgument)
  else Native.handleReadSomeRaw handle maximumBytes

/-- Retire a pipe without flushing pending output to a potentially blocked reader. -/
def closeWriteHandle (handle : IO.FS.Handle) : IO (SysResult Unit) :=
  Native.handleCloseWriteRaw handle

/-- Explicit half-close flushes first and still retires the endpoint on a write error. -/
def flushAndCloseWriteHandle (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (handle : IO.FS.Handle) : IO (SysResult Unit) := do
  let flushed ← try
    handle.flush
    pure (.ok ())
  catch error => pure (.error (errnoOfIOError error))
  let closed ← closeHandle handle
  pure (flushed *> closed)

namespace WriteEffects

open Process.Effect

inductive Operation : Type → Type where
  | write (descriptor : Fd) (bytes : ByteArray) (offset count : Nat) : Operation (SysResult USize)

def invoke : {α : Type} → Operation α → IO α
  | _, .write descriptor bytes offset count =>
      Native.writeRaw descriptor bytes (USize.ofNat offset) (USize.ofNat count)

def step (descriptor : Fd) (bytes : ByteArray) (offset : Nat) :
    Program Operation (Sum (SysResult Unit) Nat) :=
  if offset >= bytes.size then .done (.inl (.ok ()))
  else
    let remaining := bytes.size - offset
    .call (.write descriptor bytes offset remaining) fun result =>
      match result with
      | .error error =>
          if error == Errno.interrupted then .done (.inr offset)
          else .done (.inl (.error error))
      | .ok count =>
          if count == 0 then .done (.inl (.error Errno.io))
          else if count.toNat > remaining then .done (.inl (.error Errno.io))
          else .done (.inr (offset + count.toNat))

def machine (descriptor : Fd) (bytes : ByteArray) : Machine Operation Nat (SysResult Unit) :=
  ⟨step descriptor bytes⟩

/-- Exact successive slices passed to the raw write syscall; only EINTR retries a slice. -/
inductive Writes (descriptor : Fd) (bytes : ByteArray) :
    Nat → List (Event Operation) → Nat → Prop where
  | empty (offset : Nat) : Writes descriptor bytes offset [] offset
  | interrupted (offset : Nat) (trace : List (Event Operation)) (finish : Nat) :
      offset < bytes.size → Writes descriptor bytes offset trace finish →
      Writes descriptor bytes offset
        (⟨_, .write descriptor bytes offset (bytes.size - offset), .error Errno.interrupted⟩ :: trace) finish
  | written (offset : Nat) (count : USize) (trace : List (Event Operation)) (finish : Nat) :
      offset < bytes.size → 0 < count.toNat → count.toNat ≤ bytes.size - offset →
      Writes descriptor bytes (offset + count.toNat) trace finish →
      Writes descriptor bytes offset
        (⟨_, .write descriptor bytes offset (bytes.size - offset), .ok count⟩ :: trace) finish

private theorem step_finished (descriptor : Fd) (bytes : ByteArray) (offset : Nat)
    (trace : List (Event Operation))
    (execution : Executes (step descriptor bytes offset) trace (.inl (.ok ()))) :
    bytes.size ≤ offset ∧ trace = [] := by
  unfold step at execution
  split at execution
  · rename_i finished
    cases execution
    exact ⟨finished, rfl⟩
  · cases execution with
    | call execution =>
      rename_i tail result
      cases result with
      | error error => dsimp only at execution; split at execution <;> cases execution
      | ok count =>
          dsimp only at execution
          split at execution
          · cases execution
          · split at execution <;> cases execution

private theorem step_continues (descriptor : Fd) (bytes : ByteArray) (offset next : Nat)
    (trace : List (Event Operation))
    (execution : Executes (step descriptor bytes offset) trace (.inr next)) :
    offset < bytes.size ∧
      ((next = offset ∧ trace = [⟨_, .write descriptor bytes offset (bytes.size - offset),
          .error Errno.interrupted⟩]) ∨
       ∃ count : USize, 0 < count.toNat ∧ count.toNat ≤ bytes.size - offset ∧
         next = offset + count.toNat ∧ trace = [⟨_,
           .write descriptor bytes offset (bytes.size - offset), .ok count⟩]) := by
  unfold step at execution
  split at execution
  · cases execution
  · rename_i unfinished
    refine ⟨by omega, ?_⟩
    cases execution with
    | call execution =>
      rename_i tail result
      cases result with
      | error error =>
          dsimp only at execution
          split at execution
          · rename_i interrupted
            cases execution
            have same : error = Errno.interrupted := by simpa using interrupted
            subst error
            exact Or.inl ⟨rfl, rfl⟩
          · cases execution
      | ok count =>
          dsimp only at execution
          split at execution
          · cases execution
          · rename_i nonzero
            split at execution
            · cases execution
            · rename_i bounded
              cases execution
              have nonzero : count ≠ 0 := by simpa using nonzero
              have positive : 0 < count.toNat := by
                have : count.toNat ≠ 0 := by
                  intro zero
                  apply nonzero
                  exact USize.toNat_inj.mp zero
                omega
              exact Or.inr ⟨count, positive, by omega, rfl, rfl⟩

/-- Successful writeAll submits every byte once, in order, despite short writes and EINTR. -/
theorem success_writes_exact (descriptor : Fd) (bytes : ByteArray) (offset : Nat)
    (bounded : offset ≤ bytes.size) (trace : List (Event Operation))
    (execution : (machine descriptor bytes).Executes offset trace (.ok ())) :
    Writes descriptor bytes offset trace bytes.size := by
  generalize resultEq : Except.ok () = result at execution
  revert bounded
  induction execution with
  | done execution =>
      intro bounded
      rw [← resultEq] at execution
      obtain ⟨finished, rfl⟩ := step_finished _ _ _ _ execution
      have same := Nat.le_antisymm bounded finished
      simpa only [same] using Writes.empty (descriptor := descriptor) (bytes := bytes) bytes.size
  | next execution remaining ih =>
      intro bounded
      obtain ⟨unfinished, alternatives⟩ := step_continues _ _ _ _ _ execution
      rcases alternatives with ⟨rfl, rfl⟩ | ⟨count, positive, within, rfl, rfl⟩
      · exact .interrupted _ _ _ unfinished (ih resultEq bounded)
      · exact .written _ _ _ _ unfinished positive within (ih resultEq (by omega))

end WriteEffects

/-- Write the complete payload, retrying interrupted and partial writes in Lean. -/
def writeAll (descriptor : Fd) (bytes : ByteArray) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => pure (← (WriteEffects.machine descriptor bytes).interpret WriteEffects.invoke 0).val

def fsync (descriptor : Fd) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => Native.fsyncRaw descriptor

def fchmod600 (descriptor : Fd) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => Native.fchmodRaw descriptor Constants.privateFileMode

/-- Restrict an open file or directory to its owner's read/write/execute bits. -/
def fchmod700 (descriptor : Fd) : IO (SysResult Unit) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () => Native.fchmodRaw descriptor Constants.privateExecutableFileMode

structure FileIdentity where
  device : UInt64
  inode : UInt64
deriving BEq, DecidableEq, Repr

/--
Complete no-follow metadata snapshot of one directory entry.  `mode` is the
raw `st_mode` word; `modifiedNanos` and `changedNanos` carry `st_mtim` and
`st_ctim` as nanoseconds since the Unix epoch, packed as the two's-complement
64-bit total so a pre-epoch stamp survives the boundary bit-for-bit.
-/
structure StatSnapshot where
  mode : UInt64
  uid : UInt64
  gid : UInt64
  linkCount : UInt64
  sizeBits : UInt64
  modifiedNanos : UInt64
  changedNanos : UInt64
  identity : FileIdentity
deriving BEq, DecidableEq, Repr

/-- File-type bits of a snapshot's raw mode word. -/
def StatSnapshot.typeBits (stat : StatSnapshot) : UInt64 :=
  stat.mode &&& Constants.fileTypeMask

def StatSnapshot.isDirectory (stat : StatSnapshot) : Bool :=
  stat.typeBits == Constants.directoryType

def StatSnapshot.isRegularFile (stat : StatSnapshot) : Bool :=
  stat.typeBits == Constants.regularFileType

def StatSnapshot.isSymbolicLink (stat : StatSnapshot) : Bool :=
  stat.typeBits == Constants.symlinkType

private def decodeStat (values : Array UInt64) : SysResult StatSnapshot :=
  match values[0]?, values[1]?, values[2]?, values[3]?, values[4]?,
      values[5]?, values[6]?, values[7]?, values[8]? with
  | some mode, some uid, some linkCount, some sizeBits, some device,
      some inode, some gid, some modifiedNanos, some changedNanos =>
      .ok { mode, uid, gid, linkCount, sizeBits, modifiedNanos, changedNanos,
            identity := { device, inode } }
  | _, _, _, _, _, _, _, _, _ => .error Errno.io

private def fstat (descriptor : Fd) : IO (SysResult StatSnapshot) := do
  match ← Native.fstatRaw descriptor with
  | .error error => pure (.error error)
  | .ok values => pure (decodeStat values)

/-- Read the current metadata of an open descriptor. -/
def statDescriptor (descriptor : Fd) : IO (SysResult StatSnapshot) :=
  fstat descriptor

private def fstatAt
    (directory : Fd) (name : String) (flags : Int32) :
    IO (SysResult StatSnapshot) := do
  match ← Native.fstatAtRaw directory name flags with
  | .error error => pure (.error error)
  | .ok values => pure (decodeStat values)

private def fstatAtBytes
    (directory : Fd) (name : ByteArray) (flags : Int32) :
    IO (SysResult StatSnapshot) := do
  match ← Native.fstatAtBytesRaw directory name flags with
  | .error error => pure (.error error)
  | .ok values => pure (decodeStat values)

private def lstat (path : String) : IO (SysResult StatSnapshot) := do
  if !validCString path then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.lstatRaw path with
    | .error error => pure (.error error)
    | .ok values => pure (decodeStat values)

/--
Full no-follow metadata snapshot of one pathname (`lstat(2)`).  The snapshot
includes type/permission mode, owner and group, link count, byte size, nanosecond
modification/change stamps, and the stable device/inode identity.
-/
def statPathNoFollow (path : String) : IO (SysResult StatSnapshot) :=
  lstat path

/-- `AT_FDCWD` (-100) through the adapter's `int32_t` descriptor cast.  The
descriptor is ignored by `fstatat(2)` for absolute pathnames, which is the
only shape `statPathFollow` accepts. -/
private def atFdcwd : Fd := 0xffff_ff9c

/--
Full symlink-following metadata snapshot of one absolute pathname
(`fstatat(AT_FDCWD, path, 0)`, i.e. `stat(2)`).  Every symbolic-link
component including the final one is resolved, so a dangling link reports
`ENOENT`.
-/
def statPathFollow (path : String) : IO (SysResult StatSnapshot) := do
  if !validCString path || !path.startsWith "/" then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.fstatAtRaw atFdcwd path 0 with
    | .error error => pure (.error error)
    | .ok values => pure (decodeStat values)

private def fileType (stat : StatSnapshot) : UInt64 := stat.mode &&& Constants.fileTypeMask
private def isDirectory (stat : StatSnapshot) : Bool := fileType stat == Constants.directoryType
private def isRegular (stat : StatSnapshot) : Bool := fileType stat == Constants.regularFileType
private def isSocket (stat : StatSnapshot) : Bool := fileType stat == Constants.socketType

private def ownedBy (stat : StatSnapshot) (user : UInt32) : Bool :=
  stat.uid == UInt64.ofNat user.toNat

private def permissionBits (stat : StatSnapshot) (mask : UInt64) : UInt64 :=
  stat.mode &&& mask

private def openPath (path : String) (flags : Int32) (mode : UInt32 := 0) :
    IO (SysResult Fd) := do
  if !validCString path then pure (.error Errno.invalidArgument)
  else Native.openRaw path flags mode

/-- `access(path, X_OK)` with definitive absence/permission mapped to `false`. -/
def isExecutablePath (path : String) : IO (SysResult Bool) := do
  if !validCString path then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.accessRaw path Constants.xOk with
    | .ok () => pure (.ok true)
    | .error error =>
        if error == Errno.notFound || error == Errno.accessDenied then
          pure (.ok false)
        else
          pure (.error error)

/--
`access(path, W_OK)` with definitive absence/permission/read-only-filesystem
mapped to `false`.

`access(2)` checks the process's real user and group IDs. Its result is not
an authorization guarantee for a later operation or for effective IDs under
setuid execution.
-/
def isWritablePath (path : String) : IO (SysResult Bool) := do
  if !validCString path then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.accessRaw path Constants.wOk with
    | .ok () => pure (.ok true)
    | .error error =>
        if error == Errno.notFound || error == Errno.accessDenied ||
            error == Errno.readOnlyFileSystem then
          pure (.ok false)
        else
          pure (.error error)

/--
`access(path, R_OK)` with definitive absence/permission mapped to `false`.
The real-versus-effective id caveat documented on `isWritablePath` applies
here identically.
-/
def isReadablePath (path : String) : IO (SysResult Bool) := do
  if !validCString path then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.accessRaw path Constants.rOk with
    | .ok () => pure (.ok true)
    | .error error =>
        if error == Errno.notFound || error == Errno.accessDenied then
          pure (.ok false)
        else
          pure (.error error)

private def maxSymlinkTargetBytes : UInt32 := 65_536

private def readLinkSized
    (path : String) (capacity : UInt32) : Nat → IO (SysResult ByteArray)
  | 0 => pure (.error Errno.overflow)
  | fuel + 1 => do
      match ← Native.readlinkRaw path capacity with
      | .error error => pure (.error error)
      | .ok bytes =>
          if bytes.size < capacity.toNat then
            pure (.ok bytes)
          else if capacity >= maxSymlinkTargetBytes then
            pure (.error Errno.overflow)
          else
            readLinkSized path (min (capacity * 2) maxSymlinkTargetBytes) fuel

/--
Read one symbolic link's exact target bytes without following the final
component.  `ENOENT` reports an absent entry and `EINVAL` a present entry that
is not a symbolic link, exactly as `readlink(2)` distinguishes them.  The
buffer starts at the no-follow `lstat` size (kernel-synthesized links report
zero, so a `PATH_MAX`-friendly floor applies) and doubles on truncation, so a
target replaced by a longer one between the two operations is still returned
completely or rejected with `EOVERFLOW` at the 64 KiB policy bound.
-/
def readLinkPath (path : String) : IO (SysResult ByteArray) := do
  match ← lstat path with
  | .error error => pure (.error error)
  | .ok stat =>
      let hint := min (stat.sizeBits + 1) (UInt64.ofNat maxSymlinkTargetBytes.toNat)
      let capacity := max (UInt32.ofNat hint.toNat) 256
      readLinkSized path capacity 10

private def isFlatNameBytes (name : ByteArray) : Bool :=
  !name.isEmpty && name != ".".toUTF8 && name != "..".toUTF8 &&
    !name.data.any (fun byte => byte == 0 || byte == 47)

private def isFlatName (name : String) : Bool :=
  validCString name && isFlatNameBytes name.toUTF8

private def directoryOpenFlags : Int32 :=
  Constants.oRdonly ||| Constants.oDirectory ||| Constants.oNofollow ||| Constants.oCloexec

private def writablePrivateFileFlags : Int32 :=
  Constants.oWronly ||| Constants.oCreat ||| Constants.oExcl ||| Constants.oNofollow ||| Constants.oCloexec

private def readablePrivateFileFlags : Int32 :=
  Constants.oRdonly ||| Constants.oNonblock |||
    Constants.oNofollow ||| Constants.oCloexec

private def readableFollowingFileFlags : Int32 :=
  Constants.oRdonly ||| Constants.oNonblock ||| Constants.oCloexec

private def readWritePrivateFileFlags : Int32 :=
  Constants.oRdwr ||| Constants.oNonblock |||
    Constants.oNofollow ||| Constants.oCloexec

private def validateDirectoryDescriptor
    (descriptor : Fd) : IO (SysResult FileIdentity) := do
  match ← fstat descriptor with
  | .error error => pure (.error error)
  | .ok stat =>
      if isDirectory stat && stat.linkCount > 0 then
        pure (.ok stat.identity)
      else
        pure (.error Errno.permissionDenied)

private def validatePrivateDirectoryDescriptor
    (descriptor : Fd) : IO (SysResult FileIdentity) := do
  match ← fstat descriptor with
  | .error error => pure (.error error)
  | .ok stat =>
      let owner ← Native.geteuidRaw
      if isDirectory stat && ownedBy stat owner &&
          permissionBits stat Constants.allPermissionBits ==
            UInt64.ofNat Constants.privateDirectoryMode.toNat &&
          stat.linkCount > 0 then
        pure (.ok stat.identity)
      else
        pure (.error Errno.permissionDenied)

/--
Check stable device/inode identity for a retained directory capability.
This check does not require owner-private mode: callers that require `0700`
permissions must use the private-directory validation operations.
-/
def retainedDirectoryMatches
    (directory : Fd) (expected : FileIdentity) : IO (SysResult Bool) := do
  if !validCInt directory then
    pure (.error Errno.invalidArgument)
  else
    match ← validateDirectoryDescriptor directory with
    | .error error => pure (.error error)
    | .ok actual => pure (.ok (actual == expected))

private def validateOpenedDirectory
    (descriptor : Fd) : IO (SysResult (Fd × FileIdentity)) := do
  match ← validateDirectoryDescriptor descriptor with
  | .ok identity => pure (.ok (descriptor, identity))
  | .error error => closeThenError descriptor error

/--
Open an arbitrary canonical directory without following its final component,
and retain its device/inode identity.  Unlike `openPrivateDirectoryWithIdentity`
this deliberately does not constrain owner or mode.
-/
def openDirectoryWithIdentity
    (path : String) : IO (SysResult (Fd × FileIdentity)) := do
  match ← openPath path directoryOpenFlags with
  | .error error => pure (.error error)
  | .ok descriptor => validateOpenedDirectory descriptor

/--
Open one mode-neutral directory relative to an already retained directory.
The final component is flat and `O_NOFOLLOW`; the returned descriptor carries
the opened directory's stable device/inode identity.  "Mode-neutral" removes
the owner/mode predicate, not the access check implied by `O_RDONLY`.  This is
intentionally weaker than `openPrivateDirectoryAt`: callers that adopt a newly
created third-party directory beneath a private parent can harden its mode
through the descriptor before publishing it as a private capability.
-/
def openDirectoryAt
    (directory : Fd) (name : String) : IO (SysResult (Fd × FileIdentity)) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtRaw directory name directoryOpenFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor => validateOpenedDirectory descriptor

/-- Byte-preserving mode-neutral directory open for names obtained from `readdir`. -/
def openDirectoryAtBytes
    (directory : Fd) (name : ByteArray) : IO (SysResult (Fd × FileIdentity)) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtBytesRaw directory name directoryOpenFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor => validateOpenedDirectory descriptor

private def validateOpenedPrivateDirectory
    (descriptor : Fd) : IO (SysResult (Fd × FileIdentity)) := do
  match ← validatePrivateDirectoryDescriptor descriptor with
  | .ok identity => pure (.ok (descriptor, identity))
  | .error error => closeThenError descriptor error

/-- Open a private generation directory and retain its stable device/inode. -/
def openPrivateDirectoryWithIdentity
    (path : String) : IO (SysResult (Fd × FileIdentity)) := do
  match ← openPath path directoryOpenFlags with
  | .error error => pure (.error error)
  | .ok descriptor => validateOpenedPrivateDirectory descriptor

def openPrivateDirectory (path : String) : IO (SysResult Fd) := do
  match ← openPrivateDirectoryWithIdentity path with
  | .error error => pure (.error error)
  | .ok (descriptor, _) => pure (.ok descriptor)

/-- Open one private directory relative to an already retained parent. -/
def openPrivateDirectoryAt
    (directory : Fd) (name : String) : IO (SysResult (Fd × FileIdentity)) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtRaw directory name directoryOpenFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor => validateOpenedPrivateDirectory descriptor

/-- Byte-preserving private-directory open for names obtained from `readdir`. -/
def openPrivateDirectoryAtBytes
    (directory : Fd) (name : ByteArray) : IO (SysResult (Fd × FileIdentity)) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtBytesRaw directory name directoryOpenFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor => validateOpenedPrivateDirectory descriptor

/--
Create exactly one owner-private directory beneath a retained descriptor.
The caller decides whether `EEXIST` is acceptable and when the parent must be
synced; this operation never follows or constructs a multi-component path.
-/
def mkdirPrivateAt (directory : Fd) (name : String) : IO (SysResult Unit) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    Native.mkdirAtRaw directory name Constants.privateDirectoryMode

/-- Revalidate a retained private-directory descriptor and its identity. -/
def retainedPrivateDirectoryMatches
    (directory : Fd) (expected : FileIdentity) : IO (SysResult Bool) := do
  if !validCInt directory then
    pure (.error Errno.invalidArgument)
  else
    match ← validatePrivateDirectoryDescriptor directory with
    | .error error => pure (.error error)
    | .ok actual => pure (.ok (actual == expected))

private def closeWithValue
    (descriptor : Fd) (result : SysResult Bool) : IO (SysResult Bool) := do
  let closed ← close descriptor
  match result with
  | .error error => pure (.error error)
  | .ok value =>
      match closed with
      | .error error => pure (.error error)
      | .ok () => pure (.ok value)

/-- Reopen an arbitrary directory path and compare it with a retained capability. -/
def directoryPathMatches
    (path : String) (expected : FileIdentity) : IO (SysResult Bool) := do
  match ← openDirectoryWithIdentity path with
  | .error error => pure (.error error)
  | .ok (descriptor, actual) => closeWithValue descriptor (.ok (actual == expected))

/-- Reopen one mode-neutral child and compare it with a retained capability. -/
def directoryAtMatches
    (directory : Fd) (name : String) (expected : FileIdentity) :
    IO (SysResult Bool) := do
  match ← openDirectoryAt directory name with
  | .error error => pure (.error error)
  | .ok (descriptor, actual) => closeWithValue descriptor (.ok (actual == expected))

/-- Reopen the configured generation path and compare it with the retained capability. -/
def privateDirectoryPathMatches
    (path : String) (expected : FileIdentity) : IO (SysResult Bool) := do
  match ← openPrivateDirectoryWithIdentity path with
  | .error error => pure (.error error)
  | .ok (descriptor, actual) => closeWithValue descriptor (.ok (actual == expected))

/-- Reopen a child directory and compare it with the retained capability. -/
def privateDirectoryAtMatches
    (directory : Fd) (name : String) (expected : FileIdentity) :
    IO (SysResult Bool) := do
  match ← openPrivateDirectoryAt directory name with
  | .error error => pure (.error error)
  | .ok (descriptor, actual) => closeWithValue descriptor (.ok (actual == expected))

/--
Walk from the root, including the physical working directory for relative
paths. An intermediate symlink could itself be a credential entry, even
when its target is outside the directory. Never follow one. Open the final
name relative to the very parent checked here.
-/
private def openGenerationLock
    (path : String) (flags : Int32) (credentials : FileIdentity) :
    IO (SysResult Fd) := do
  if !validCString path then return .error Errno.invalidArgument
  let mut absolute := path
  unless path.startsWith "/" do
    try absolute := ((← IO.currentDir) / path).toString
    catch error => return .error (errnoOfIOError error)
  let components := absolute.splitOn "/"
  let some file := components.getLast? | return .error Errno.invalidArgument
  if !isFlatName file then return .error Errno.invalidArgument
  let mut current ← openDirectoryWithIdentity "/"
  for name in components.dropLast do
    if name.isEmpty || name == "." then continue
    match current with
    | .error error => return .error error
    | .ok (directory, identity) =>
        if identity == credentials then return ← closeThenError directory Errno.invalidArgument
        -- Components are NUL-free and split at '/'. Resolve '..' in the kernel.
        let next ← Native.openAtRaw directory name directoryOpenFlags 0
        closeIgnoringErrors directory
        match next with
        | .error error => return .error error
        | .ok descriptor => current ← validateOpenedDirectory descriptor
  match current with
  | .error error => return .error error
  | .ok (directory, identity) =>
      if identity == credentials then return ← closeThenError directory Errno.invalidArgument
      let opened ← Native.openAtRaw directory file flags Constants.privateFileMode
      closeIgnoringErrors directory
      return opened

def acquireLifetimeLock (path : String) (credentials : Option FileIdentity := none) :
    IO (SysResult Fd) := do
  let flags := Constants.oRdwr ||| Constants.oCreat ||| Constants.oNonblock |||
    Constants.oNofollow ||| Constants.oCloexec
  let opened ← match credentials with
    | some excluded => openGenerationLock path flags excluded
    | none => openPath path flags Constants.privateFileMode
  match opened with
  | .error error => pure (.error error)
  | .ok descriptor =>
      match ← fstat descriptor with
      | .error error => closeThenError descriptor error
      | .ok stat =>
          let owner ← Native.geteuidRaw
          -- Never adopt an existing hard link to a credential as the lock.
          if !isRegular stat || !ownedBy stat owner || (credentials.isSome && stat.linkCount != 1) then
            closeThenError descriptor Errno.permissionDenied
          else
            match ← Native.fchmodRaw descriptor Constants.privateFileMode with
            | .error error => closeThenError descriptor error
            | .ok () =>
                match ← Native.flockRaw descriptor
                    (Constants.lockExclusive ||| Constants.lockNonblocking) with
                | .error error => closeThenError descriptor error
                | .ok () => pure (.ok descriptor)

def validateBootstrapSource
    (descriptor : Fd) (maximumBytes : UInt64) : IO (SysResult UInt64) := do
  if maximumBytes == 0 || maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match validateFd descriptor with
    | .error error => pure (.error error)
    | .ok () =>
        match ← fstat descriptor with
        | .error error => pure (.error error)
        | .ok stat =>
            let owner ← Native.geteuidRaw
            let positiveSize := stat.sizeBits > 0 && stat.sizeBits <= Constants.signedInt64Max
            if isRegular stat && ownedBy stat owner &&
                permissionBits stat Constants.allPermissionBits ==
                  UInt64.ofNat Constants.privateFileMode.toNat &&
                stat.linkCount == 0 && positiveSize && stat.sizeBits <= maximumBytes then
              pure (.ok stat.sizeBits)
            else
              pure (.error Errno.invalidArgument)

/--
Open the guard-materialized bootstrap relative to the already validated
credential-directory descriptor.  `O_NOFOLLOW` makes the open itself reject a
symlink; descriptor metadata then proves regular-file type, current-user
ownership, exact `0600` mode, a live directory link, and a bounded positive
size before any secret bytes are read.
-/
def openBootstrapInput
    (directory : Fd) (maximumBytes : UInt64)
    (name : String := defaultBootstrapFileName) : IO (SysResult (Fd × UInt64)) := do
  if !validBootstrapFileName name || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match validateFd directory with
    | .error error => pure (.error error)
    | .ok () =>
        match ← Native.openAtRaw directory name
            readablePrivateFileFlags 0 with
        | .error error => pure (.error error)
        | .ok descriptor =>
            match ← fstat descriptor with
            | .error error => closeThenError descriptor error
            | .ok stat =>
                let owner ← Native.geteuidRaw
                let validSize := stat.sizeBits > 0 && stat.sizeBits <= maximumBytes
                if isRegular stat && ownedBy stat owner &&
                    permissionBits stat Constants.allPermissionBits ==
                      UInt64.ofNat Constants.privateFileMode.toNat &&
                    stat.linkCount > 0 && validSize then
                  pure (.ok (descriptor, stat.sizeBits))
                else
                  closeThenError descriptor Errno.permissionDenied

def openBootstrapOutput (directory : Fd)
    (name : String := defaultBootstrapFileName) : IO (SysResult Fd) := do
  if !validBootstrapFileName name || !validCInt directory then
    pure (.error Errno.invalidArgument)
  else
    Native.openAtRaw directory name
      writablePrivateFileFlags Constants.privateFileMode

/-- Create a new private regular file below a retained directory descriptor. -/
def openPrivateOutputAt (directory : Fd) (name : String) : IO (SysResult Fd) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    Native.openAtRaw directory name writablePrivateFileFlags Constants.privateFileMode

/--
Open an existing owner-private regular file for append without following a
link. This operation neither creates nor truncates the target.
-/
def openPrivateAppendAt (directory : Fd) (name : String) : IO (SysResult Fd) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    let flags := Constants.oWronly ||| Constants.oAppend |||
      Constants.oNonblock ||| Constants.oNofollow ||| Constants.oCloexec
    match ← Native.openAtRaw directory name flags 0 with
    | .error error => pure (.error error)
    | .ok descriptor =>
        match ← fstat descriptor with
        | .error error => closeThenError descriptor error
        | .ok stat =>
            let owner ← Native.geteuidRaw
            if isRegular stat && ownedBy stat owner &&
                permissionBits stat Constants.allPermissionBits ==
                  UInt64.ofNat Constants.privateFileMode.toNat &&
                stat.linkCount > 0 then
              pure (.ok descriptor)
            else
              closeThenError descriptor Errno.permissionDenied

/--
Open an existing owner-private regular file for positioned read/write access
without following a link. The caller owns the returned descriptor and may use
`seekAbsolute`/`truncate` while enforcing its higher-level record protocol.
-/
def openPrivateReadWriteAt (directory : Fd) (name : String) :
    IO (SysResult Fd) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtRaw directory name readWritePrivateFileFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor =>
        match ← fstat descriptor with
        | .error error => closeThenError descriptor error
        | .ok stat =>
            let owner ← Native.geteuidRaw
            if isRegular stat && ownedBy stat owner &&
                permissionBits stat Constants.allPermissionBits ==
                  UInt64.ofNat Constants.privateFileMode.toNat &&
                stat.linkCount > 0 then
              pure (.ok descriptor)
            else
              closeThenError descriptor Errno.permissionDenied

/-- Stable identity of an already-open descriptor, without applying file policy. -/
def descriptorIdentity (descriptor : Fd) : IO (SysResult FileIdentity) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat => pure (.ok stat.identity)

/-- Size of an already-open descriptor, rejected if it exceeds signed `off_t`. -/
def descriptorSize (descriptor : Fd) : IO (SysResult UInt64) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat =>
        if stat.sizeBits > Constants.signedInt64Max then
          pure (.error Errno.overflow)
        else
          pure (.ok stat.sizeBits)

/-- Duplicate one descriptor into a fresh close-on-exec capability. -/
def duplicate (descriptor : Fd) : IO (SysResult Fd) := do
  match validateFd descriptor with
  | .error error => pure (.error error)
  | .ok () =>
      match ← Native.fcntlSetRaw descriptor Constants.fDupFdCloexec 0 with
      | .error error => pure (.error error)
      | .ok duplicateRaw =>
          if duplicateRaw < 0 then
            pure (.error Errno.io)
          else
            pure (.ok (UInt32.ofNat duplicateRaw.toInt.natAbs))

/--
Validate the exact postcondition of a newly created operation lease: current
owner, regular file, one live link, no bytes, and mode `0600`.
-/
def validatePrivateEmptyFile
    (descriptor : Fd) : IO (SysResult FileIdentity) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        if isRegular stat && ownedBy stat owner &&
            permissionBits stat Constants.allPermissionBits ==
              UInt64.ofNat Constants.privateFileMode.toNat &&
            stat.linkCount == 1 && stat.sizeBits == 0 then
          pure (.ok stat.identity)
        else
          pure (.error Errno.permissionDenied)

private def validateExactOwnedFileMode
    (descriptor : Fd) (expectedIdentity : FileIdentity)
    (expectedSize expectedMode : UInt64) : IO (SysResult Unit) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        if stat.identity == expectedIdentity && isRegular stat &&
            ownedBy stat owner &&
            permissionBits stat Constants.allPermissionBits ==
              expectedMode &&
            stat.linkCount == 1 && stat.sizeBits == expectedSize then
          pure (.ok ())
        else
          pure (.error Errno.permissionDenied)

/--
Validate an already-open prepared file against its captured identity and exact
publication policy: current owner, regular, one live link, mode `0600`, and the
expected byte size.  Keeping this descriptor-relative avoids a second
path-lookup between open and validation.
-/
def validateExactPrivateFile
    (descriptor : Fd) (expectedIdentity : FileIdentity)
    (expectedSize : UInt64) : IO (SysResult Unit) :=
  validateExactOwnedFileMode descriptor expectedIdentity expectedSize
    (UInt64.ofNat Constants.privateFileMode.toNat)

/-- Exact descriptor-relative postcondition for one owner-executable file. -/
def validateExactPrivateExecutableFile
    (descriptor : Fd) (expectedIdentity : FileIdentity)
    (expectedSize : UInt64) : IO (SysResult Unit) :=
  validateExactOwnedFileMode descriptor expectedIdentity expectedSize
    (UInt64.ofNat Constants.privateExecutableFileMode.toNat)

/--
Exact descriptor-relative postcondition for a workspace file whose complete
permission mode is either private data (`0600`) or private executable (`0700`).
No other owner, group, or world bits are admitted.
-/
def validateExactPrivateDataOrExecutableFile
    (descriptor : Fd) (expectedIdentity : FileIdentity)
    (expectedSize : UInt64) : IO (SysResult Unit) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        let permissions := permissionBits stat Constants.allPermissionBits
        if stat.identity == expectedIdentity && isRegular stat &&
            ownedBy stat owner &&
            (permissions == UInt64.ofNat Constants.privateFileMode.toNat ||
              permissions ==
                UInt64.ofNat Constants.privateExecutableFileMode.toNat) &&
            stat.linkCount == 1 && stat.sizeBits == expectedSize then
          pure (.ok ())
        else
          pure (.error Errno.permissionDenied)

/-- `fstatat(..., AT_SYMLINK_NOFOLLOW)`: every present entry, including a symlink, is present. -/
def entryPresentAtNoFollow
    (directory : Fd) (name : String) : IO (SysResult Bool) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAt directory name Constants.atSymlinkNofollow with
    | .ok _ => pure (.ok true)
    | .error error =>
        if error == Errno.notFound then pure (.ok false) else pure (.error error)

/-- Compare one no-follow path entry with the identity of a retained descriptor. -/
def entryAtMatchesIdentity
    (directory : Fd) (name : String) (expected : FileIdentity) :
    IO (SysResult Bool) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAt directory name Constants.atSymlinkNofollow with
    | .ok stat => pure (.ok (stat.identity == expected))
    | .error error =>
        if error == Errno.notFound then pure (.ok false) else pure (.error error)

/--
Capture the stable identity of one Unix-domain socket entry without following
its final path component.  Callers retain this capability across an external
server lifetime and compare it again before any destructive unlink.
!-/
def socketEntryIdentityAt
    (directory : Fd) (name : String) : IO (SysResult FileIdentity) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAt directory name Constants.atSymlinkNofollow with
    | .error error => pure (.error error)
    | .ok stat =>
        if isSocket stat && stat.linkCount > 0 then pure (.ok stat.identity)
        else pure (.error Errno.permissionDenied)

/-- Validate both identity and the exact empty-private-file lease contract. -/
def privateEmptyFileAtMatches
    (directory : Fd) (name : String) (expected : FileIdentity) :
    IO (SysResult Bool) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAt directory name Constants.atSymlinkNofollow with
    | .error error =>
        if error == Errno.notFound then pure (.ok false) else pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        pure (.ok <|
          stat.identity == expected && isRegular stat && ownedBy stat owner &&
            permissionBits stat Constants.allPermissionBits ==
              UInt64.ofNat Constants.privateFileMode.toNat &&
            stat.linkCount == 1 && stat.sizeBits == 0)

/-- Positive post-unlink evidence for the exact descriptor that was created. -/
def descriptorIsUnlinked
    (descriptor : Fd) (expected : FileIdentity) : IO (SysResult Bool) := do
  if !validCInt descriptor then
    pure (.error Errno.invalidArgument)
  else
    match ← fstat descriptor with
    | .error error => pure (.error error)
    | .ok stat => pure (.ok (stat.identity == expected && stat.linkCount == 0))

namespace RandomEffects

open Process.Effect

inductive Operation : Type → Type where
  | random (maximum : UInt32) : Operation (SysResult ByteArray)

def invoke : {α : Type} → Operation α → IO α
  | _, .random maximum => Native.randomBytesRaw maximum

def step (state : Nat × ByteArray) : Program Operation (Sum (SysResult ByteArray) (Nat × ByteArray)) :=
  if state.1 == 0 then .done (.inl (.ok state.2))
  else .call (.random (UInt32.ofNat state.1)) fun result => .done <|
    match result with
    | .error error =>
        if error == Errno.interrupted then .inr state else .inl (.error error)
    | .ok bytes =>
        if bytes.isEmpty || bytes.size > state.1 then .inl (.error Errno.io)
        else .inr (state.1 - bytes.size, state.2 ++ bytes)

def machine : Machine Operation (Nat × ByteArray) (SysResult ByteArray) := ⟨step⟩

def read (remaining : Nat) (accumulator : ByteArray) : IO (SysResult ByteArray) := do
  pure (← machine.interpret invoke (remaining, accumulator)).val

end RandomEffects

private def secureRandomLoop := RandomEffects.read

/-- Read exactly `count` kernel-random bytes; the native adapter performs one operation per call. -/
def secureRandomBytes (count : UInt32) : IO (SysResult ByteArray) := do
  if count == 0 || count > 256 then
    pure (.error Errno.invalidArgument)
  else
    secureRandomLoop count.toNat ByteArray.empty

private def validateBoundedRegularInputDescriptor
    (descriptor : Fd) (maximumBytes : UInt64) (allowEmpty : Bool) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) := do
  match ← fstat descriptor with
  | .error error => closeThenError descriptor error
  | .ok stat =>
      let validSize := stat.sizeBits <= maximumBytes &&
        (allowEmpty || stat.sizeBits > 0)
      if isRegular stat && stat.linkCount > 0 && validSize then
        pure (.ok (descriptor, stat.sizeBits, stat.identity))
      else
        closeThenError descriptor Errno.permissionDenied

private def openBoundedRegularInputAtCore
    (directory : Fd) (name : String) (maximumBytes : UInt64)
    (allowEmpty : Bool) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) := do
  if !validCInt directory || !isFlatName name || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtRaw directory name readablePrivateFileFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor =>
        validateBoundedRegularInputDescriptor descriptor maximumBytes allowEmpty

/--
Open a nonempty bounded ordinary file relative to a retained directory without
following its final component.  This is the mode/owner-neutral counterpart of
`openPrivateInputAt`, used for Git's repository-owned `.git` indirection file.
-/
def openBoundedRegularInputAt
    (directory : Fd) (name : String) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) :=
  openBoundedRegularInputAtCore directory name maximumBytes false

/--
Open a bounded ordinary file, including a zero-byte file, relative to a
retained directory without following its final component.  Ownership and mode
policy remain with the caller; regular-file type, a live link, and the size
bound are checked against the returned descriptor before it is published.
-/
def openBoundedRegularInputAtAllowEmpty
    (directory : Fd) (name : String) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) :=
  openBoundedRegularInputAtCore directory name maximumBytes true

/--
Open a bounded ordinary file, including a zero-byte file, by pathname without
following its final component.  Ownership and mode policy remain with the
caller; regular-file type, a live link, and the size bound are checked against
the returned descriptor before it is published.
-/
def openBoundedRegularInputPathAllowEmpty
    (path : String) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) := do
  if !validCString path || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match ← openPath path readablePrivateFileFlags with
    | .error error => pure (.error error)
    | .ok descriptor =>
        validateBoundedRegularInputDescriptor descriptor maximumBytes true

/--
Open a bounded ordinary file by pathname while following the selected path's
symlink, then validate the opened descriptor with `fstat`. This narrow variant
exists for system-selected files such as platform trust bundles, whose stable
public path is commonly a symlink. Callers still receive only a regular,
linked, size-bounded descriptor with close-on-exec set.
-/
def openBoundedRegularInputPathFollowAllowEmpty
    (path : String) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) := do
  if !validCString path || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match ← openPath path readableFollowingFileFlags with
    | .error error => pure (.error error)
    | .ok descriptor =>
        validateBoundedRegularInputDescriptor descriptor maximumBytes true

/--
Compare one no-follow regular-file pathname with an already captured identity.
This binds a descriptor-pinned external input back to the canonical path used
to acquire it without opening a second descriptor or following a replacement
symlink.
-/
def regularFilePathMatchesIdentity
    (path : String) (expected : FileIdentity) : IO (SysResult Bool) := do
  match ← lstat path with
  | .ok stat =>
      pure (.ok (stat.identity == expected && isRegular stat && stat.linkCount > 0))
  | .error error =>
      if error == Errno.notFound then pure (.ok false) else pure (.error error)

namespace PrivateInputEffects

open Process.Effect

inductive Operation : Type → Type where
  | openAt (directory : Fd) (name : String) : Operation (SysResult Fd)
  | stat (descriptor : Fd) : Operation (SysResult StatSnapshot)
  | owner : Operation UInt32
  | close (descriptor : Fd) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .openAt directory name =>
      Native.openAtRaw directory name readablePrivateFileFlags 0
  | _, .stat descriptor => fstat descriptor
  | _, .owner => Native.geteuidRaw
  | _, .close descriptor => Native.closeRaw descriptor

/-- Policy is checked against the opened descriptor, not a pathname snapshot. -/
def Authenticated (stat : StatSnapshot) (owner : UInt32) (maximumBytes : UInt64) : Bool :=
  isRegular stat && ownedBy stat owner &&
    permissionBits stat Constants.allPermissionBits ==
      UInt64.ofNat Constants.privateFileMode.toNat &&
    stat.linkCount > 0 && (stat.sizeBits > 0 && stat.sizeBits <= maximumBytes)

def reject (descriptor : Fd) (error : Errno) :
    Program Operation (SysResult (Fd × UInt64)) :=
  .call (.close descriptor) fun _ => .done (.error error)

def program
    (directory : Fd) (name : String) (maximumBytes : UInt64) :
    Program Operation (SysResult (Fd × UInt64)) :=
  if !validCInt directory || !isFlatName name || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    .done (.error Errno.invalidArgument)
  else
    .call (.openAt directory name) fun opened =>
      match opened with
      | .error error => .done (.error error)
      | .ok descriptor => .call (.stat descriptor) fun observed =>
          match observed with
          | .error error => reject descriptor error
          | .ok stat => .call .owner fun owner =>
              if Authenticated stat owner maximumBytes then
                .done (.ok (descriptor, stat.sizeBits))
              else reject descriptor Errno.permissionDenied

private theorem reject_not_success
    (descriptor : Fd) (error : Errno) (result : Fd × UInt64)
    (trace : List (Event Operation)) :
    ¬ Executes (reject descriptor error) trace (.ok result) := by
  intro execution
  cases execution with
  | call execution => cases execution

/-- Success contains the exact successful open/stat/owner observations and checks. -/
theorem success_authenticated
    (directory descriptor : Fd) (name : String) (maximumBytes size : UInt64)
    (trace : List (Event Operation))
    (execution : Executes (program directory name maximumBytes) trace
      (.ok (descriptor, size))) :
    ∃ stat owner, Authenticated stat owner maximumBytes = true ∧ size = stat.sizeBits ∧
      trace = [⟨_, .openAt directory name, .ok descriptor⟩,
        ⟨_, .stat descriptor, .ok stat⟩, ⟨_, .owner, owner⟩] := by
  unfold program at execution
  split at execution
  · cases execution
  · cases execution with
    | call execution =>
      rename_i tail opened
      cases opened with
      | error error => cases execution
      | ok actual =>
        cases execution with
        | call execution =>
          rename_i tail observed
          cases observed with
          | error error => exact False.elim (reject_not_success _ _ _ _ execution)
          | ok stat =>
            cases execution with
            | call execution =>
              rename_i tail owner
              dsimp only at execution
              split at execution
              · rename_i accepted
                cases execution
                exact ⟨stat, owner, accepted, rfl, rfl⟩
              · exact False.elim (reject_not_success _ _ _ _ execution)

def openChecked (directory : Fd) (name : String) (maximumBytes : UInt64) :
    IO {result : SysResult (Fd × UInt64) //
      ∃ trace, Executes (program directory name maximumBytes) trace result} :=
  (program directory name maximumBytes).interpret invoke

end PrivateInputEffects

/-- Open a descriptor-authenticated, bounded private input relative to a retained directory. -/
def openPrivateInputAt
    (directory : Fd) (name : String) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64)) := do
  return (← PrivateInputEffects.openChecked directory name maximumBytes).val

/--
Byte-preserving private-file open for cleanup of names returned by `readdir`.
Unlike metadata consumption this admits an empty crash-interrupted temporary,
but still requires a current-owner regular file, exact `0600`, a live link,
and a bounded size.
-/
def openPrivateInputAtBytesAllowEmpty
    (directory : Fd) (name : ByteArray) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64)) := do
  if !validCInt directory || !isFlatNameBytes name || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtBytesRaw directory name readablePrivateFileFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor =>
        match ← fstat descriptor with
        | .error error => closeThenError descriptor error
        | .ok stat =>
            let owner ← Native.geteuidRaw
            if isRegular stat && ownedBy stat owner &&
                permissionBits stat Constants.allPermissionBits ==
                  UInt64.ofNat Constants.privateFileMode.toNat &&
                stat.linkCount > 0 && stat.sizeBits <= maximumBytes then
              pure (.ok (descriptor, stat.sizeBits))
            else
              closeThenError descriptor Errno.permissionDenied

/--
Open one byte-named regular workspace file whose exact mode is private data
(`0600`) or private executable (`0700`). Unlike the cleanup-oriented byte API
above, this requires exactly one live link and returns the captured inode
identity so a higher-level descriptor owner can reject rename-and-replace
races before publishing metadata.
-/
def openExactPrivateDataOrExecutableInputAtBytesAllowEmpty
    (directory : Fd) (name : ByteArray) (maximumBytes : UInt64) :
    IO (SysResult (Fd × UInt64 × FileIdentity)) := do
  if !validCInt directory || !isFlatNameBytes name || maximumBytes == 0 ||
      maximumBytes > Constants.signedInt64Max then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtBytesRaw directory name readablePrivateFileFlags 0 with
    | .error error => pure (.error error)
    | .ok descriptor =>
        match ← fstat descriptor with
        | .error error => closeThenError descriptor error
        | .ok stat =>
            let owner ← Native.geteuidRaw
            let permissions :=
              permissionBits stat Constants.allPermissionBits
            if isRegular stat && ownedBy stat owner &&
                (permissions == UInt64.ofNat Constants.privateFileMode.toNat ||
                  permissions ==
                    UInt64.ofNat Constants.privateExecutableFileMode.toNat) &&
                stat.linkCount == 1 && stat.sizeBits <= maximumBytes then
              pure (.ok (descriptor, stat.sizeBits, stat.identity))
            else
              closeThenError descriptor Errno.permissionDenied

/--
Revalidate the exact byte-named private-data-or-executable file observed by
`openExactPrivateDataOrExecutableInputAtBytesAllowEmpty` without following a
replacement.
-/
def exactPrivateDataOrExecutableFileAtBytesMatches
    (directory : Fd) (name : ByteArray) (expected : FileIdentity)
    (expectedSize : UInt64) : IO (SysResult Bool) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAtBytes directory name Constants.atSymlinkNofollow with
    | .error error =>
        if error == Errno.notFound then pure (.ok false) else pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        let permissions := permissionBits stat Constants.allPermissionBits
        pure (.ok <|
          stat.identity == expected && isRegular stat && ownedBy stat owner &&
            (permissions == UInt64.ofNat Constants.privateFileMode.toNat ||
              permissions ==
                UInt64.ofNat Constants.privateExecutableFileMode.toNat) &&
            stat.linkCount == 1 && stat.sizeBits == expectedSize)

def unlinkAt (directory : Fd) (name : String) : IO (SysResult Unit) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    Native.unlinkAtRaw directory name 0

/-- Remove one empty flat child directory without following it. -/
def removeDirectoryAt (directory : Fd) (name : String) : IO (SysResult Unit) := do
  if !validCInt directory || !isFlatName name then
    pure (.error Errno.invalidArgument)
  else
    Native.unlinkAtRaw directory name Constants.atRemoveDirectory

/-- Byte-preserving removal of one empty directory returned by `readdir`. -/
def removeDirectoryAtBytes
    (directory : Fd) (name : ByteArray) : IO (SysResult Unit) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    Native.unlinkAtBytesRaw directory name Constants.atRemoveDirectory

inductive EntryKind where
  | directory
  | other
deriving BEq, DecidableEq, Repr

/-- No-follow file type used by descriptor-rooted inventory collectors. -/
inductive ObservedEntryKind where
  | directory
  | regular
  | other
deriving BEq, DecidableEq, Repr

/--
One byte-preserving no-follow directory-entry observation.  The identity is a
race fence, not an exported ownership capability; callers must still open and
validate the appropriate exact descriptor before using it.
-/
structure EntryObservation where
  kind : ObservedEntryKind
  identity : FileIdentity
  sizeBytes : UInt64
deriving BEq, DecidableEq, Repr

/--
Full no-follow metadata snapshot of one byte-named child below a retained
directory.  This is the evidence-carrying counterpart of
`observeEntryAtBytesNoFollow` for callers that must retain the complete
stable attributes rather than a classification.
-/
def statEntryAtBytesNoFollow
    (directory : Fd) (name : ByteArray) : IO (SysResult StatSnapshot) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    fstatAtBytes directory name Constants.atSymlinkNofollow

/-- Observe a byte-named child without following its final component. -/
def observeEntryAtBytesNoFollow
    (directory : Fd) (name : ByteArray) :
    IO (SysResult EntryObservation) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAtBytes directory name Constants.atSymlinkNofollow with
    | .error error => pure (.error error)
    | .ok stat =>
        let kind :=
          if isDirectory stat then .directory
          else if isRegular stat then .regular
          else .other
        pure (.ok {
          kind
          identity := stat.identity
          sizeBytes := stat.sizeBits
        })

/-- Classify a byte-named child without ever following a symbolic link. -/
def entryKindAtBytesNoFollow
    (directory : Fd) (name : ByteArray) : IO (SysResult EntryKind) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAtBytes directory name Constants.atSymlinkNofollow with
    | .error error => pure (.error error)
    | .ok stat => pure (.ok (if isDirectory stat then .directory else .other))

/--
Compare a byte-named private child with a stable directory identity without
opening another descriptor.  The no-follow metadata observation preserves the
same owner, exact-mode, live-link, and directory predicates as
`openPrivateDirectoryAtBytes`; absence is an identity mismatch rather than an
I/O failure.
-/
def privateDirectoryAtBytesMatches
    (directory : Fd) (name : ByteArray) (expected : FileIdentity) :
    IO (SysResult Bool) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    match ← fstatAtBytes directory name Constants.atSymlinkNofollow with
    | .error error =>
        if error == Errno.notFound then pure (.ok false) else pure (.error error)
    | .ok stat =>
        let owner ← Native.geteuidRaw
        pure (.ok <|
          stat.identity == expected && isDirectory stat && ownedBy stat owner &&
            permissionBits stat Constants.allPermissionBits ==
              UInt64.ofNat Constants.privateDirectoryMode.toNat &&
            stat.linkCount > 0)

/-- Atomically rename one flat component to another below retained directories. -/
def renameAt
    (oldDirectory : Fd) (oldName : String)
    (newDirectory : Fd) (newName : String) : IO (SysResult Unit) := do
  if !validCInt oldDirectory || !validCInt newDirectory ||
      !isFlatName oldName || !isFlatName newName then
    pure (.error Errno.invalidArgument)
  else
    Native.renameAtRaw oldDirectory oldName newDirectory newName

/--
Publish a second name for one retained regular file.  Unlike `renameat`, this
fails with `EEXIST` instead of replacing an existing target, which provides a
portable descriptor-relative no-replace publication primitive.
-/
def linkAtNoReplace
    (oldDirectory : Fd) (oldName : String)
    (newDirectory : Fd) (newName : String) : IO (SysResult Unit) := do
  if !validCInt oldDirectory || !validCInt newDirectory ||
      !isFlatName oldName || !isFlatName newName then
    pure (.error Errno.invalidArgument)
  else
    Native.linkAtRaw oldDirectory oldName newDirectory newName 0

/-- Byte-preserving form used when cleaning arbitrary POSIX directory names. -/
def unlinkAtBytes (directory : Fd) (name : ByteArray) : IO (SysResult Unit) := do
  if !validCInt directory || !isFlatNameBytes name then
    pure (.error Errno.invalidArgument)
  else
    Native.unlinkAtBytesRaw directory name 0

structure DirectoryListing where
  names : Array ByteArray
  /-- A scan/close failure observed after every name in `names` was read. -/
  error : Option Errno := none
deriving BEq

private partial def scanDirectory
    (stream : DirectoryStream) (capacity : Nat) (names : Array ByteArray) :
    IO DirectoryListing := do
  if names.size >= capacity then
    pure { names }
  else
    match ← Native.readdirRaw stream with
    | .error error => pure { names, error := some error }
    | .ok none => pure { names }
    | .ok (some name) =>
        if name == ".".toUTF8 || name == "..".toUTF8 then
          scanDirectory stream capacity names
        else
          scanDirectory stream capacity (names.push name)

private def finishDirectoryScan
    (stream : DirectoryStream) (result : DirectoryListing) : IO DirectoryListing := do
  let closeResult ← Native.closedirRaw stream
  match result.error, closeResult with
  | some _, _ => pure result
  | none, .error error => pure { result with error := some error }
  | none, .ok () => pure result

/--
Return up to `maximumEntries + 1` byte-preserving flat names. An error opening
the scan is returned as `Except.error`; an error after names have been read is
retained beside those names so security cleanup cannot accidentally discard
work that remains safe to perform.
-/
def listDirectoryNames
    (directory : Fd) (maximumEntries : UInt32) :
    IO (SysResult DirectoryListing) := do
  if !validCInt directory || maximumEntries.toNat > maxCredentialCleanupEntries then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.openAtRaw directory "." directoryOpenFlags 0 with
    | .error error => pure (.error error)
    | .ok scanDescriptor =>
        match ← Native.fdopendirRaw scanDescriptor with
        | .error error => closeThenError scanDescriptor error
        | .ok stream =>
            let result ← scanDirectory stream (maximumEntries.toNat + 1) #[]
            pure (.ok (← finishDirectoryScan stream result))

inductive RetireRequestState where
  | absent
  | valid
  | invalid
  deriving Repr, BEq

def inspectRetireRequest : Option String → IO RetireRequestState
  | none => pure .absent
  | some path => do
      match ← lstat path with
      | .error error =>
          if error == Errno.notFound then pure .absent else pure .invalid
      | .ok stat =>
          let owner ← Native.geteuidRaw
          if isRegular stat && ownedBy stat owner &&
              permissionBits stat Constants.basicPermissionBits ==
                UInt64.ofNat Constants.privateFileMode.toNat &&
              stat.linkCount == 1 then
            pure .valid
          else
            pure .invalid

inductive OperationLeaseState where
  | empty
  | busy
  | invalid
  deriving Repr, BEq

namespace LeaseDirectoryEffects

inductive Operation : Type → Type where
  | read (stream : DirectoryStream) : Operation (SysResult (Option ByteArray))

def invoke : {α : Type} → Operation α → IO α
  | _, .read stream => Native.readdirRaw stream

def machine (stream : DirectoryStream) : Process.Effect.Machine Operation Unit OperationLeaseState where
  step _ := .call (.read stream) fun result => .done <| match result with
    | .error _ => .inl .invalid
    | .ok none => .inl .empty
    | .ok (some name) =>
        if name == ".".toUTF8 || name == "..".toUTF8 then .inr () else .inl .busy

end LeaseDirectoryEffects

private def operationLeaseContents (stream : DirectoryStream) : IO OperationLeaseState := do
  pure (← (LeaseDirectoryEffects.machine stream).interpret LeaseDirectoryEffects.invoke ()).val

def inspectOperationLeases (path : String) : IO OperationLeaseState := do
  match ← openPath path directoryOpenFlags with
  | .error _ => pure .invalid
  | .ok descriptor =>
      match ← fstat descriptor with
      | .error _ =>
          closeIgnoringErrors descriptor
          pure .invalid
      | .ok stat =>
          let owner ← Native.geteuidRaw
          if !isDirectory stat || !ownedBy stat owner ||
              permissionBits stat Constants.basicPermissionBits !=
                UInt64.ofNat Constants.privateDirectoryMode.toNat then
            closeIgnoringErrors descriptor
            pure .invalid
          else
            match ← Native.fdopendirRaw descriptor with
            | .error _ =>
                closeIgnoringErrors descriptor
                pure .invalid
            | .ok stream =>
                let state ← operationLeaseContents stream
                match ← Native.closedirRaw stream with
                | .error _ => pure .invalid
                | .ok () => pure state

structure SocketPair where
  guard : Fd
  child : Fd
  deriving Repr, BEq

/--
Pure custody decision for the close that commits one reserved-endpoint
relocation.  A diagnostic reported after an invoked Linux close can reject the
configuration, but it can never restore authority over the original number.
-/
private inductive RelocationClosePlan where
  | readyWithDuplicate
  | failWithOriginal (error : Errno)
  | failWithDuplicate (error : Errno)
  deriving Repr, BEq, DecidableEq

private def relocationClosePlan
    (result : LinuxCloseConsumption) (injectedDiagnostic : Option Errno) :
    RelocationClosePlan :=
  match result with
  | .notInvoked error => .failWithOriginal error
  | .consumed nativeDiagnostic =>
      match nativeDiagnostic.orElse fun _ => injectedDiagnostic with
      | none => .readyWithDuplicate
      | some error => .failWithDuplicate error

private def RelocationClosePlan.retainsOriginal : RelocationClosePlan → Bool
  | .failWithOriginal _ => true
  | .readyWithDuplicate | .failWithDuplicate _ => false

private theorem consumedRelocationNeverRetainsOriginal
    (nativeDiagnostic injectedDiagnostic : Option Errno) :
    (relocationClosePlan (.consumed nativeDiagnostic) injectedDiagnostic).retainsOriginal =
      false := by
  cases nativeDiagnostic <;> cases injectedDiagnostic <;> rfl

private theorem cleanConsumedRelocationUsesDuplicate :
    relocationClosePlan (.consumed none) none = .readyWithDuplicate := by
  rfl

private theorem consumedRelocationDiagnosticRetainsDuplicate (error : Errno) :
    relocationClosePlan (.consumed (some error)) none = .failWithDuplicate error := by
  rfl

private theorem nativeRelocationDiagnosticTakesPrecedence
    (nativeDiagnostic injectedDiagnostic : Errno) :
    relocationClosePlan (.consumed (some nativeDiagnostic)) (some injectedDiagnostic) =
      .failWithDuplicate nativeDiagnostic := by
  rfl

private theorem injectedRelocationDiagnosticRetainsDuplicate (error : Errno) :
    relocationClosePlan (.consumed none) (some error) = .failWithDuplicate error := by
  rfl

private theorem uninvokedRelocationRetainsOriginal
    (error : Errno) (injectedDiagnostic : Option Errno) :
    relocationClosePlan (.notInvoked error) injectedDiagnostic = .failWithOriginal error := by
  rfl

/-- A failed relocation always returns the sole descriptor still owning it. -/
private inductive MoveAwayResult where
  | ready (descriptor : Fd)
  | failed (error : Errno) (retained : Fd)

/-- Every configuration failure carries both exact endpoints still owned. -/
private inductive SocketPairConfigurationResult where
  | ready (pair : SocketPair)
  | failed (error : Errno) (retained : SocketPair)

def setCloseOnExec (descriptor : Fd) : IO (SysResult Unit) := do
  match ← Native.fcntlGetRaw descriptor Constants.fGetFd with
  | .error error => pure (.error error)
  | .ok flags =>
      pure ((← Native.fcntlSetRaw descriptor Constants.fSetFd (flags ||| Constants.fdCloexec)).map fun _ => ())

private def setSocketTimeout (descriptor : Fd) (milliseconds : UInt32) :
    IO (SysResult Unit) := do
  let seconds := Int64.ofNat (milliseconds / 1000).toNat
  let microseconds := Int32.ofNat ((milliseconds % 1000) * 1000).toNat
  match ← Native.setsockoptTimevalRaw descriptor Constants.solSocket Constants.soReceiveTimeout
      seconds microseconds with
  | .error error => pure (.error error)
  | .ok () =>
      Native.setsockoptTimevalRaw descriptor Constants.solSocket Constants.soSendTimeout seconds microseconds

private def moveAwayFrom
    (descriptor reserved : Fd)
    (afterRelocationClose : Fd → Fd → IO (Option Errno)) : IO MoveAwayResult := do
  if descriptor != reserved then
    pure (.ready descriptor)
  else if reserved == Constants.cIntMax then
    pure (.failed Errno.overflow descriptor)
  else
    match ← Native.fcntlSetRaw descriptor Constants.fDupFdCloexec
        (Int32.ofNat (reserved.toNat + 1)) with
    | .error error => pure (.failed error descriptor)
    | .ok duplicateRaw =>
        if duplicateRaw < 0 then
          pure (.failed Errno.io descriptor)
        else
          let duplicate := UInt32.ofNat duplicateRaw.toInt.natAbs
          let closeResult ← closeLinuxConsumed descriptor
          let injectedDiagnostic ← match closeResult with
            | .notInvoked _ => pure none
            | .consumed _ =>
                try afterRelocationClose descriptor duplicate
                catch error => pure (some (errnoOfIOError error))
          match relocationClosePlan closeResult injectedDiagnostic with
          | .readyWithDuplicate => pure (.ready duplicate)
          | .failWithOriginal error =>
              closeIgnoringErrors duplicate
              pure (.failed error descriptor)
          | .failWithDuplicate error => pure (.failed error duplicate)

private def closeSocketPair (pair : SocketPair) : IO Unit := do
  discard <| closeLinuxConsumed pair.guard
  if pair.child != pair.guard then discard <| closeLinuxConsumed pair.child

private def configureSocketPair
    (pair : SocketPair) (reserved timeoutMilliseconds : UInt32)
    (alreadyCloexec : Bool)
    (afterRelocationClose : Fd → Fd → IO (Option Errno)) :
    IO SocketPairConfigurationResult := do
  unless alreadyCloexec do
    for descriptor in [pair.guard, pair.child] do
      if let .error error ← setCloseOnExec descriptor then return .failed error pair
  for descriptor in [pair.guard, pair.child] do
    if let .error error ← setSocketTimeout descriptor timeoutMilliseconds then
      return .failed error pair
  match ← moveAwayFrom pair.guard reserved afterRelocationClose with
  | .failed error retained =>
      pure (.failed error { guard := retained, child := pair.child })
  | .ready guard =>
      match ← moveAwayFrom pair.child reserved afterRelocationClose with
      | .failed error retained => pure (.failed error { guard, child := retained })
      | .ready child => pure (.ready { guard, child })

private def configureOwnedSocketPair
    (pair : SocketPair) (reserved timeoutMilliseconds : UInt32)
    (alreadyCloexec : Bool)
    (afterRelocationClose : Fd → Fd → IO (Option Errno)) :
    IO (SysResult SocketPair) := do
  if pair.guard == pair.child || !validCInt pair.guard || !validCInt pair.child ||
      !validCInt reserved || timeoutMilliseconds == 0 ||
      timeoutMilliseconds.toNat > maxTimeoutMs then
    closeSocketPair pair
    pure (.error Errno.invalidArgument)
  else
    match ← configureSocketPair pair reserved timeoutMilliseconds alreadyCloexec afterRelocationClose with
    | .ready configured => pure (.ok configured)
    | .failed error retained =>
        closeSocketPair retained
        pure (.error error)

/--
Test-only post-close seam for an already-owned pair. The hook runs only after
the real Linux `close(2)` invocation and receives the consumed original plus
the retained duplicate; it must not close either argument. This function
requires distinct valid endpoints, consumes `pair` on error or invalid
configuration input, and transfers the configured pair to the caller on
success.
-/
def configureOwnedSocketPairForTesting
    (pair : SocketPair) (reserved timeoutMilliseconds : UInt32)
    (afterRelocationClose : Fd → Fd → IO (Option Errno)) :
    IO (SysResult SocketPair) :=
  configureOwnedSocketPair pair reserved timeoutMilliseconds false afterRelocationClose

def socketPair (reserved : Fd) (timeoutMilliseconds : UInt32) :
    IO (SysResult SocketPair) := do
  if !validCInt reserved || timeoutMilliseconds == 0 ||
      timeoutMilliseconds.toNat > maxTimeoutMs then
    pure (.error Errno.invalidArgument)
  else
    let socketType := Constants.sockStream ||| Constants.sockCloexec
    match ← Native.socketPairRaw Constants.afUnix socketType 0 with
    | .error error => pure (.error error)
    | .ok (guard, child) =>
        let pair : SocketPair := { guard, child }
        configureOwnedSocketPair pair reserved timeoutMilliseconds
          (Constants.sockCloexec != 0) fun _ _ => pure none

private def validateCStringArray (values : Array String) : Bool :=
  values.all validCString

private def lastEnvironmentValue?
    (environment : Array (String × String)) (name : String) : Option String :=
  environment.foldl
    (fun found pair => if pair.1 == name then some pair.2 else found) none

/-- Omit shell-lifetime temporary directories from the supervised child environment. -/
private def transientNixEnvironmentNames
    (inherited : Array (String × String)) : Array String :=
  match lastEnvironmentValue? inherited "NIX_BUILD_TOP" with
  | none => #[]
  | some buildTop =>
      if buildTop.isEmpty then #[]
      else
        #["TEMP", "TMP", "TMPDIR"].filter fun name =>
          lastEnvironmentValue? inherited name == some buildTop

private def daemonEnvironment (controlFd : Fd) : IO (SysResult (Array String)) := do
  try
    let inherited ← Std.Internal.UV.System.osEnviron
    let transientNix := transientNixEnvironmentNames inherited
    let mut environment := #[]
    for (name, value) in inherited do
      if name != ProcessGuard.controlFdEnvironmentVariable &&
          name != ProcessGuard.protocolEnvironmentVariable &&
          name != "NIX_BUILD_TOP" && !transientNix.contains name then
        environment := environment.push (name ++ "=" ++ value)
    environment := environment.push
      (ProcessGuard.controlFdEnvironmentVariable ++ "=" ++ toString controlFd)
    environment := environment.push
      (ProcessGuard.protocolEnvironmentVariable ++ "=" ++ ProcessGuard.protocolVersion)
    if validateCStringArray environment then pure (.ok environment)
    else pure (.error Errno.invalidArgument)
  catch error =>
    pure (.error (errnoOfIOError error))

private def setupFileActions
    (actions : SpawnFileActions) (childControl guardControl controlFd : Fd) :
    IO (SysResult Unit) := do
  match ← Native.spawnFileActionsAddClose actions guardControl with
  | .error error => pure (.error error)
  | .ok () =>
      match ← Native.spawnFileActionsAddDup2 actions childControl controlFd with
      | .error error => pure (.error error)
      | .ok () => Native.spawnFileActionsAddClose actions childControl

private def addDefaultSignals (signalSet : SignalSet) : IO (SysResult Unit) := do
  for signal in #[Constants.signalHangup, Constants.signalInterrupt, Constants.signalQuit,
      Constants.signalTerminate, Constants.signalPipe, Constants.signalChild] do
    if let .error error ← Native.signalSetAdd signalSet signal then return .error error
  return .ok ()

private def setupSpawnAttributes (attributes : SpawnAttributes) : IO (SysResult Unit) := do
  match ← Native.spawnAttributesSetPgroup attributes 0 with
  | .error error => pure (.error error)
  | .ok () =>
      match ← Native.signalSetInit with
      | .error error => pure (.error error)
      | .ok signalSet =>
          let signalResult ← do
            match ← addDefaultSignals signalSet with
            | .error error => pure (.error error)
            | .ok () => Native.spawnAttributesSetSignalDefault attributes signalSet
          discard <| Native.signalSetDestroy signalSet
          match signalResult with
          | .error error => pure (.error error)
          | .ok () =>
              Native.spawnAttributesSetFlags attributes
                (Constants.spawnSetProcessGroup ||| Constants.spawnSetSignalDefault)

private def spawnWithEnvironment
    (arguments environment : Array String)
    (childControl guardControl controlFd : Fd) : IO (SysResult Pid) := do
  match ← Native.spawnFileActionsInit with
  | .error error => pure (.error error)
  | .ok actions =>
      let result ← do
        match ← setupFileActions actions childControl guardControl controlFd with
        | .error error => pure (.error error)
        | .ok () =>
            match ← Native.spawnAttributesInit with
            | .error error => pure (.error error)
            | .ok attributes =>
                let spawned ← do
                  match ← setupSpawnAttributes attributes with
                  | .error error => pure (.error error)
                  | .ok () =>
                      Native.posixSpawnpRaw arguments[0]! actions attributes arguments environment
                discard <| Native.spawnAttributesDestroy attributes
                pure spawned
      discard <| Native.spawnFileActionsDestroy actions
      pure result

def spawnDaemon
    (arguments : Array String)
    (childControl guardControl controlFd : Fd) : IO (SysResult Pid) := do
  if arguments.isEmpty || arguments[0]!.isEmpty || !validateCStringArray arguments ||
      !validCInt childControl || !validCInt guardControl || !validCInt controlFd ||
      childControl == guardControl || childControl == controlFd || guardControl == controlFd then
    pure (.error Errno.invalidArgument)
  else
    match ← daemonEnvironment controlFd with
    | .error error => pure (.error error)
    | .ok environment =>
        spawnWithEnvironment arguments environment childControl guardControl controlFd

structure PollResult where
  readable : Bool
  hangup : Bool
  error : Bool
  invalid : Bool
  deriving Repr, BEq

def pollOne (descriptor : Fd) (timeoutMilliseconds : UInt32) :
    IO (SysResult PollResult) := do
  if !validCInt descriptor || timeoutMilliseconds.toNat > maxTimeoutMs then
    pure (.error Errno.invalidArgument)
  else
    let events := Constants.pollIn ||| Constants.pollHangup
    match ← Native.pollRaw descriptor (Int32.ofNat events.toNat)
        (Int32.ofNat timeoutMilliseconds.toNat) with
    | .error error => pure (.error error)
    | .ok observed =>
        pure (.ok {
          readable := (observed &&& Constants.pollIn) != 0
          hangup := (observed &&& Constants.pollHangup) != 0
          error := (observed &&& Constants.pollError) != 0
          invalid := (observed &&& Constants.pollInvalid) != 0
        })

/--
Only report a reaped child. Even without WUNTRACED, waitpid may return a
traced child's stop. Keep waiting through stops and continued notifications.
-/
def waitPidOnce (pid : Pid) (blocking : Bool) : IO (SysResult (Option WaitStatus)) := do
  if pid == 0 || !validCInt pid then
    pure (.error Errno.invalidArgument)
  else
    match ← Native.waitpidRaw (Int32.ofNat pid.toNat) (if blocking then 0 else Constants.waitNoHang) with
    | .error error => pure (.error error)
    | .ok (returned, status) =>
        if returned == 0 then pure (.ok none)
        else if returned != pid then pure (.error Errno.noChild)
        else if Native.waitStatusTerminatedRaw status then pure (.ok (some status))
        else pure (.ok none)

def waitPidNoHang (pid : Pid) : IO (SysResult (Option WaitStatus)) :=
  waitPidOnce pid false

/-- Decode the portable wait-status layout and retain the guard's exit policy. -/
def waitStatusExitCode (status : WaitStatus) : UInt32 :=
  let termination := status &&& 0x7f
  if termination == 0 then
    (status >>> 8) &&& 0xff
  else if termination != 0x7f then
    128 + termination
  else
    UInt32.ofNat ProcessGuard.eofExitCode

def monotonicMilliseconds : IO (SysResult UInt64) := do
  let now ← IO.monoMsNow
  if now > Constants.unsignedInt64MaxNat then pure (.error Errno.overflow)
  else pure (.ok (UInt64.ofNat now))

def sleepMilliseconds (milliseconds : UInt32) : IO (SysResult Unit) := do
  if milliseconds.toNat > maxTimeoutMs then
    pure (.error Errno.invalidArgument)
  else
    IO.sleep milliseconds
    pure (.ok ())

def openReadyFile (path : String) : IO (SysResult Fd) := do
  match ← openPath path writablePrivateFileFlags Constants.privateFileMode with
  | .error error => pure (.error error)
  | .ok descriptor =>
      match ← Native.fchmodRaw descriptor Constants.privateFileMode with
      | .ok () => pure (.ok descriptor)
      | .error error =>
          closeIgnoringErrors descriptor
          if validCString path then discard <| Native.unlinkRaw path
          pure (.error error)

def unlinkPath (path : String) : IO (SysResult Unit) := do
  if !validCString path then pure (.error Errno.invalidArgument)
  else Native.unlinkRaw path

def unsetGuardEnvironment : IO (SysResult Unit) := do
  let mut firstError : Option Errno := none
  for name in #[ProcessGuard.controlFdEnvironmentVariable,
      ProcessGuard.protocolEnvironmentVariable] do
    try
      Std.Internal.UV.System.osUnsetenv name
    catch error =>
      if firstError.isNone then firstError := some (errnoOfIOError error)
  match firstError with
  | none => pure (.ok ())
  | some error => pure (.error error)

def execvp (arguments : Array String) : IO (SysResult Unit) := do
  if arguments.isEmpty || arguments[0]!.isEmpty || !validateCStringArray arguments then
    pure (.error Errno.invalidArgument)
  else
    Native.execvpRaw arguments[0]! arguments

end ProcessGuard.Posix
