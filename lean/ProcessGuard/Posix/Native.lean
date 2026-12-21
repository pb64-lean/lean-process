module

public import ProcessGuard.Posix.Constants
public import ProcessGuard.Posix.Types

public section

/-!
# Raw POSIX bindings

Every extern here is deliberately one operation wide.  Callers in Lean
own constants, validation, retries, sequencing, classification, and cleanup.
External objects serialize access with close and reject use after close. Their
finalizers provide a fallback when explicit cleanup is skipped.
-/

namespace ProcessGuard.Posix.Native

open ProcessGuard.Posix

@[extern "lean_process_guard_program_name_raw"]
opaque programNameRaw : IO String

@[extern "lean_process_guard_strerror_raw"]
opaque strerrorRaw (error : Errno) : String

@[extern "lean_process_guard_umask_raw"]
opaque umaskRaw (mode : UInt32) : IO UInt32

@[extern "lean_process_guard_getrlimit_raw"]
opaque getrlimitRaw (resource : UInt32) : IO (SysResult (UInt64 × UInt64))

@[extern "lean_process_guard_setrlimit_raw"]
opaque setrlimitRaw
    (resource : UInt32) (soft hard : UInt64) : IO (SysResult Unit)

@[extern "lean_process_guard_getpgrp_raw"]
opaque getpgrpRaw : IO Pgid

@[extern "lean_process_guard_getsid_raw"]
opaque getsidRaw (pid : Pid) : IO (SysResult Pid)

@[extern "lean_process_guard_setsid_raw"]
opaque setsidRaw : IO (SysResult Pid)

@[extern "lean_process_guard_setpgid_raw"]
opaque setpgidRaw (pid : Pid) (group : Pgid) : IO (SysResult Unit)

@[extern "lean_process_guard_getpgid_raw"]
opaque getpgidRaw (pid : Pid) : IO (SysResult Pgid)

@[extern "lean_process_guard_kill_raw"]
opaque killRaw (target signal : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_signal_default_raw"]
opaque signalDefaultRaw (signal : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_pidfd_open_raw"]
opaque pidfdOpenRaw (pid flags : UInt32) : IO (SysResult Fd)

@[extern "lean_process_guard_pidfd_send_signal_raw"]
opaque pidfdSendSignalRaw
    (descriptor : Fd) (signal : Int32) (flags : UInt32) : IO (SysResult Unit)

/-- Observe a child exit without releasing its PID or consuming its wait right. -/
@[extern "lean_process_guard_observe_child_exit_raw"]
opaque observeChildExitRaw (pid : UInt32) : IO (SysResult Unit)

@[extern "lean_process_guard_close_raw"]
opaque closeRaw (descriptor : Fd) : IO (SysResult Unit)

@[extern "lean_process_guard_lseek_raw"]
opaque lseekRaw
    (descriptor : Fd) (offset : Int64) (whence : Int32) : IO (SysResult Int64)

@[extern "lean_process_guard_ftruncate_raw"]
opaque ftruncateRaw
    (descriptor : Fd) (length : UInt64) : IO (SysResult Unit)

@[extern "lean_process_guard_read_raw"]
opaque readRaw (descriptor : Fd) (maximumBytes : UInt32) : IO (SysResult ByteArray)

@[extern "lean_process_guard_handle_read_some_raw"]
opaque handleReadSomeRaw
    (handle : @& IO.FS.Handle) (maximumBytes : UInt32) :
    IO (SysResult ByteArray)

/-- Borrow the FILE while duplicating its descriptor with close-on-exec. -/
@[extern "lean_process_guard_handle_duplicate_raw"]
opaque handleDuplicateRaw (handle : @& IO.FS.Handle) : IO (SysResult Fd)

@[extern "lean_process_guard_handle_dup_raw"]
private opaque handleDupRaw
    (handle : @& IO.FS.Handle) (replacement : Fd) : IO (SysResult Fd)

/-- An invalid byte range returns `EINVAL` before the syscall. -/
@[extern "lean_process_guard_write_raw"]
opaque writeRaw
    (descriptor : Fd) (bytes : @& ByteArray) (offset count : USize) :
    IO (SysResult USize)

@[extern "lean_process_guard_fsync_raw"]
opaque fsyncRaw (descriptor : Fd) : IO (SysResult Unit)

@[extern "lean_process_guard_fchmod_raw"]
opaque fchmodRaw (descriptor : Fd) (mode : UInt32) : IO (SysResult Unit)

@[extern "lean_process_guard_flock_raw"]
opaque flockRaw (descriptor : Fd) (operation : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_open_raw"]
opaque openRaw
    (path : @& String) (flags : Int32) (mode : UInt32) : IO (SysResult Fd)

@[extern "lean_process_guard_access_raw"]
opaque accessRaw (path : @& String) (mode : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_openat_raw"]
private opaque openAtTerminatedRaw
    (directory : Fd) (name : @& ByteArray) (flags : Int32) (mode : UInt32) :
    IO (SysResult Fd)

/-- Convert a Lean string to a terminated byte path before crossing the ABI. -/
def openAtRaw
    (directory : Fd) (name : String) (flags : Int32) (mode : UInt32) :
    IO (SysResult Fd) :=
  openAtTerminatedRaw directory (name.toUTF8.push 0) flags mode

/-- Append the C terminator in Lean; the native adapter performs only `openat`. -/
def openAtBytesRaw
    (directory : Fd) (name : ByteArray) (flags : Int32) (mode : UInt32) :
    IO (SysResult Fd) :=
  openAtTerminatedRaw directory (name.push 0) flags mode

@[extern "lean_process_guard_mkdirat_raw"]
private opaque mkdirAtTerminatedRaw
    (directory : Fd) (name : @& ByteArray) (mode : UInt32) : IO (SysResult Unit)

/-- Convert a Lean string to a terminated flat component before `mkdirat`. -/
def mkdirAtRaw
    (directory : Fd) (name : String) (mode : UInt32) : IO (SysResult Unit) :=
  mkdirAtTerminatedRaw directory (name.toUTF8.push 0) mode

@[extern "lean_process_guard_fstat_raw"]
opaque fstatRaw (descriptor : Fd) : IO (SysResult (Array UInt64))

@[extern "lean_process_guard_fstatat_raw"]
private opaque fstatAtTerminatedRaw
    (directory : Fd) (name : @& ByteArray) (flags : Int32) :
    IO (SysResult (Array UInt64))

/-- Terminate the flat component in Lean; the adapter performs only `fstatat`. -/
def fstatAtRaw
    (directory : Fd) (name : String) (flags : Int32) :
    IO (SysResult (Array UInt64)) :=
  fstatAtTerminatedRaw directory (name.toUTF8.push 0) flags

/-- Append the C terminator in Lean before byte-preserving `fstatat`. -/
def fstatAtBytesRaw
    (directory : Fd) (name : ByteArray) (flags : Int32) :
    IO (SysResult (Array UInt64)) :=
  fstatAtTerminatedRaw directory (name.push 0) flags

@[extern "lean_process_guard_lstat_raw"]
opaque lstatRaw (path : @& String) : IO (SysResult (Array UInt64))

/-- One `readlink(2)` operation; callers own buffer sizing and truncation retry. -/
@[extern "lean_process_guard_readlink_raw"]
opaque readlinkRaw
    (path : @& String) (maximumBytes : UInt32) : IO (SysResult ByteArray)

/-- One platform entropy operation; callers own retry and exact-length policy. -/
@[extern "lean_process_guard_random_bytes_raw"]
opaque randomBytesRaw (maximumBytes : UInt32) : IO (SysResult ByteArray)

@[extern "lean_process_guard_geteuid_raw"]
opaque geteuidRaw : IO UInt32

@[extern "lean_process_guard_unlink_raw"]
opaque unlinkRaw (path : @& String) : IO (SysResult Unit)

@[extern "lean_process_guard_unlinkat_raw"]
private opaque unlinkAtTerminatedRaw
    (directory : Fd) (name : @& ByteArray) (flags : Int32) : IO (SysResult Unit)

/-- Convert a Lean string to a terminated byte path before crossing the ABI. -/
def unlinkAtRaw
    (directory : Fd) (name : String) (flags : Int32) : IO (SysResult Unit) :=
  unlinkAtTerminatedRaw directory (name.toUTF8.push 0) flags

/-- Append the C terminator in Lean; the native adapter performs only `unlinkat`. -/
def unlinkAtBytesRaw
    (directory : Fd) (name : ByteArray) (flags : Int32) : IO (SysResult Unit) :=
  unlinkAtTerminatedRaw directory (name.push 0) flags

@[extern "lean_process_guard_renameat_raw"]
private opaque renameAtTerminatedRaw
    (oldDirectory : Fd) (oldName : @& ByteArray)
    (newDirectory : Fd) (newName : @& ByteArray) : IO (SysResult Unit)

/-- Terminate both flat path components in Lean; the adapter only calls `renameat`. -/
def renameAtRaw
    (oldDirectory : Fd) (oldName : String)
    (newDirectory : Fd) (newName : String) : IO (SysResult Unit) :=
  renameAtTerminatedRaw oldDirectory (oldName.toUTF8.push 0)
    newDirectory (newName.toUTF8.push 0)

@[extern "lean_process_guard_linkat_raw"]
private opaque linkAtTerminatedRaw
    (oldDirectory : Fd) (oldName : @& ByteArray)
    (newDirectory : Fd) (newName : @& ByteArray)
    (flags : Int32) : IO (SysResult Unit)

/--
Terminate both flat path components in Lean; the adapter performs one
`linkat(2)` operation.
-/
def linkAtRaw
    (oldDirectory : Fd) (oldName : String)
    (newDirectory : Fd) (newName : String)
    (flags : Int32) : IO (SysResult Unit) :=
  linkAtTerminatedRaw oldDirectory (oldName.toUTF8.push 0)
    newDirectory (newName.toUTF8.push 0) flags

@[extern "lean_process_guard_fdopendir_raw"]
opaque fdopendirRaw (descriptor : Fd) : IO (SysResult DirectoryStream)

@[extern "lean_process_guard_readdir_raw"]
opaque readdirRaw (directory : @& DirectoryStream) : IO (SysResult (Option ByteArray))

@[extern "lean_process_guard_closedir_raw"]
opaque closedirRaw (directory : @& DirectoryStream) : IO (SysResult Unit)

@[extern "lean_process_guard_socketpair_raw"]
opaque socketPairRaw
    (domain type protocol : Int32) : IO (SysResult (Fd × Fd))

/-- Integer commands only: F_GETFD, F_SETFD, F_GETFL, F_SETFL, F_DUPFD_CLOEXEC. -/
@[extern "lean_process_guard_fcntl_raw"]
private opaque fcntlRaw
    (descriptor : Fd) (command argument : Int32) : IO (SysResult Int32)

def fcntlGetRaw (descriptor : Fd) (command : Int32) : IO (SysResult Int32) :=
  fcntlRaw descriptor command 0

def fcntlSetRaw
    (descriptor : Fd) (command argument : Int32) : IO (SysResult Int32) :=
  fcntlRaw descriptor command argument

/--
Replace a write endpoint with a close-on-exec placeholder, leaving
the FILE valid for Lean's finalizer. Keep the handle borrowed through Darwin's
`fcntl` fallback. Linux installs the flag atomically in `dup3`.
-/
@[noinline] def handleCloseWriteRaw (handle : @& IO.FS.Handle) : IO (SysResult Unit) := do
  match ← openRaw "/dev/null" (Constants.oWronly ||| Constants.oCloexec) 0 with
  | .error error => pure (.error error)
  | .ok replacement =>
      let result ← match ← handleDupRaw handle replacement with
        | .error error => pure (.error error)
        | .ok descriptor =>
            if System.Platform.isOSX then
              pure ((← fcntlSetRaw descriptor Constants.fSetFd Constants.fdCloexec).map fun _ => ())
            else pure (.ok ())
      let closed ← closeRaw replacement
      pure (result *> closed)

@[extern "lean_process_guard_setsockopt_timeval_raw"]
opaque setsockoptTimevalRaw
    (descriptor : Fd) (level option : Int32)
    (seconds : Int64) (microseconds : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_poll_raw"]
opaque pollRaw
    (descriptor : Fd) (events timeoutMilliseconds : Int32) :
    IO (SysResult UInt32)

@[extern "lean_process_guard_waitpid_raw"]
opaque waitpidRaw (pid options : Int32) : IO (SysResult (Pid × WaitStatus))

@[extern "lean_process_guard_wait_status_terminated_raw"]
opaque waitStatusTerminatedRaw (status : WaitStatus) : Bool

@[extern "lean_process_guard_spawn_file_actions_init"]
opaque spawnFileActionsInit : IO (SysResult SpawnFileActions)

@[extern "lean_process_guard_spawn_file_actions_addclose"]
opaque spawnFileActionsAddClose
    (actions : @& SpawnFileActions) (descriptor : Fd) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_file_actions_adddup2"]
opaque spawnFileActionsAddDup2
    (actions : @& SpawnFileActions) (descriptor newDescriptor : Fd) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_file_actions_destroy"]
opaque spawnFileActionsDestroy (actions : @& SpawnFileActions) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_attributes_init"]
opaque spawnAttributesInit : IO (SysResult SpawnAttributes)

@[extern "lean_process_guard_spawn_attributes_setpgroup"]
opaque spawnAttributesSetPgroup
    (attributes : @& SpawnAttributes) (group : Pgid) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_attributes_setsigdefault"]
opaque spawnAttributesSetSignalDefault
    (attributes : @& SpawnAttributes) (signalSet : @& SignalSet) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_attributes_setflags"]
opaque spawnAttributesSetFlags
    (attributes : @& SpawnAttributes) (flags : UInt32) : IO (SysResult Unit)

@[extern "lean_process_guard_spawn_attributes_destroy"]
opaque spawnAttributesDestroy (attributes : @& SpawnAttributes) : IO (SysResult Unit)

/-- Allocate an initialized empty signal set. -/
@[extern "lean_process_guard_signal_set_init"]
opaque signalSetInit : IO (SysResult SignalSet)

@[extern "lean_process_guard_signal_set_empty"]
opaque signalSetEmpty (signalSet : @& SignalSet) : IO (SysResult Unit)

@[extern "lean_process_guard_signal_set_add"]
opaque signalSetAdd (signalSet : @& SignalSet) (signal : Int32) : IO (SysResult Unit)

@[extern "lean_process_guard_signal_set_destroy"]
opaque signalSetDestroy (signalSet : @& SignalSet) : IO (SysResult Unit)

@[extern "lean_process_guard_posix_spawnp_raw"]
opaque posixSpawnpRaw
    (file : @& String)
    (actions : @& SpawnFileActions) (attributes : @& SpawnAttributes)
    (arguments environment : @& Array String) : IO (SysResult Pid)

@[extern "lean_process_guard_execvp_raw"]
opaque execvpRaw
    (file : @& String) (arguments : @& Array String) : IO (SysResult Unit)

end ProcessGuard.Posix.Native
