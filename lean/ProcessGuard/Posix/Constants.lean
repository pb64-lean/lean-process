module

public section

/-!
# POSIX constants for the supported process-guard platforms

Supported targets are Darwin and Linux x86-64/AArch64.  The target headers
supply open flags that vary across Linux architectures and optional socket
flags. Lean code selects the flags for each operation.
-/

namespace ProcessGuard.Posix.Constants

private def darwin : Bool := System.Platform.isOSX

-- errno(2)
def eperm : UInt32 := 1
def enoent : UInt32 := 2
def esrch : UInt32 := 3
def eintr : UInt32 := 4
def eio : UInt32 := 5
def ebadf : UInt32 := 9
def echild : UInt32 := 10
def eacces : UInt32 := 13
def eagain : UInt32 := if darwin then 35 else 11
def ewouldblock : UInt32 := eagain
def eexist : UInt32 := 17
def efbig : UInt32 := 27
def enospc : UInt32 := 28
def erofs : UInt32 := 30
def epipe : UInt32 := 32
def emsgsize : UInt32 := if darwin then 40 else 90
def etimedout : UInt32 := if darwin then 60 else 110
def eoverflow : UInt32 := if darwin then 84 else 75
def eproto : UInt32 := if darwin then 100 else 71
def einval : UInt32 := 22

-- Integer and descriptor ABI bounds.
def cIntMax : UInt32 := 2_147_483_647
def signedInt64Max : UInt64 := 0x7fff_ffff_ffff_ffff
def unsignedInt64MaxNat : Nat := 18_446_744_073_709_551_615

-- open(2), openat(2), and descriptor operations.
@[extern "lean_process_guard_o_nofollow_raw"]
private opaque oNofollowRaw (_ : Unit) : Int32
@[extern "lean_process_guard_o_directory_raw"]
private opaque oDirectoryRaw (_ : Unit) : Int32
@[extern "lean_process_guard_o_noctty_raw"]
private opaque oNocttyRaw (_ : Unit) : Int32

def oRdonly : Int32 := 0
def oWronly : Int32 := 1
def oRdwr : Int32 := 2
def oNonblock : Int32 := if darwin then 0x00000004 else 0x00000800
def oAppend : Int32 := if darwin then 0x00000008 else 0x00000400
def oCreat : Int32 := if darwin then 0x00000200 else 0x00000040
def oExcl : Int32 := if darwin then 0x00000800 else 0x00000080
def oNofollow : Int32 := oNofollowRaw ()
def oDirectory : Int32 := oDirectoryRaw ()
def oNoctty : Int32 := oNocttyRaw ()
def oCloexec : Int32 := if darwin then 0x01000000 else 0x00080000
def atSymlinkNofollow : Int32 := if darwin then 0x0020 else 0x0100
def atRemoveDirectory : Int32 := if darwin then 0x0080 else 0x0200
def seekSet : Int32 := 0
def fGetFd : Int32 := 1
def fSetFd : Int32 := 2
def fGetFl : Int32 := 3
def fSetFl : Int32 := 4
def fDupFdCloexec : Int32 := if darwin then 67 else 1030
def fdCloexec : Int32 := 1
def lockExclusive : Int32 := 2
def lockNonblocking : Int32 := 4

-- socketpair(2) and socket options.
@[extern "lean_process_guard_sock_cloexec_raw"]
private opaque sockCloexecRaw (_ : Unit) : Int32

def afUnix : Int32 := 1
def sockStream : Int32 := 1
def sockCloexec : Int32 := sockCloexecRaw ()
def solSocket : Int32 := if darwin then 0xffff else 1
def soSendTimeout : Int32 := if darwin then 0x1005 else 21
def soReceiveTimeout : Int32 := if darwin then 0x1006 else 20

-- poll(2).
def pollIn : UInt32 := 0x0001
def pollError : UInt32 := 0x0008
def pollHangup : UInt32 := 0x0010
def pollInvalid : UInt32 := 0x0020

-- posix_spawn(3) and waitpid(2).
def spawnSetProcessGroup : UInt32 := 0x0002
def spawnSetSignalDefault : UInt32 := 0x0004
def waitNoHang : Int32 := 1

-- Signals used by the process guard.  These values agree on Darwin/Linux.
def signalHangup : Int32 := 1
def signalInterrupt : Int32 := 2
def signalQuit : Int32 := 3
def signalKill : Int32 := 9
def signalPipe : Int32 := 13
def signalTerminate : Int32 := 15
def signalChild : Int32 := if darwin then 20 else 17

-- Linux pidfd(2).  Non-Linux adapters reject these operations with ENOTSUP.
def pidfdOpenFlags : UInt32 := 0
def pidfdSignalProcessGroup : UInt32 := (1 : UInt32) <<< 2

-- getrlimit(2)/setrlimit(2). RLIMIT_NOFILE differs on Darwin and Linux.
def rlimitNofile : UInt32 := if darwin then 8 else 7

-- stat(2) mode layout and process-owned permission policy.
def fileTypeMask : UInt64 := 0o170000
def fifoType : UInt64 := 0o010000
def characterDeviceType : UInt64 := 0o020000
def directoryType : UInt64 := 0o040000
def regularFileType : UInt64 := 0o100000
def symlinkType : UInt64 := 0o120000
def socketType : UInt64 := 0o140000
def allPermissionBits : UInt64 := 0o7777
def basicPermissionBits : UInt64 := 0o0777
def privateUmask : UInt32 := 0o0077
def privateDirectoryMode : UInt32 := 0o0700
def privateFileMode : UInt32 := 0o0600
def privateExecutableFileMode : UInt32 := 0o0700

-- access(2)
def xOk : Int32 := 1
def wOk : Int32 := 2
def rOk : Int32 := 4

end ProcessGuard.Posix.Constants
