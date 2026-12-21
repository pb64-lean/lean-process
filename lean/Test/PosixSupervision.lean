import ProcessGuard.Posix.Native

namespace ProcessGuard.Test.PosixSupervision
open ProcessGuard.Posix

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def ok (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label} failed {Native.strerrorRaw error}")

private def descriptors : IO Unit := IO.FS.withTempDir fun root => do
  let path := root / "input"
  IO.FS.writeFile path "payload\n"
  let handle ← IO.FS.Handle.mk path .read
  let descriptor ← ok "duplicate borrowed handle" (← Native.handleDuplicateRaw handle)
  try
    let fdFlags ← ok "read descriptor flags" (← Native.fcntlGetRaw descriptor Constants.fGetFd)
    check (fdFlags &&& Constants.fdCloexec != 0) "duplicate lost close-on-exec"
    let flags ← ok "read status flags" (← Native.fcntlGetRaw descriptor Constants.fGetFl)
    discard <| ok "set nonblocking" (← Native.fcntlSetRaw descriptor Constants.fSetFl (flags ||| Constants.oNonblock))
    let changed ← ok "inspect status flags" (← Native.fcntlGetRaw descriptor Constants.fGetFl)
    check (changed &&& Constants.oNonblock != 0) "status flag update did not apply"
    discard <| ok "restore status flags" (← Native.fcntlSetRaw descriptor Constants.fSetFl flags)
    let bytes ← ok "read duplicate" (← Native.readRaw descriptor 3)
    check (bytes == "pay".toUTF8) "duplicate did not share the file description"
  finally
    discard <| ok "close duplicate" (← Native.closeRaw descriptor)
  check ((← handle.readToEnd) == "load\n") "closing duplicate invalidated the original FILE"

private def waitRights : IO Unit := do
  let child ← IO.Process.spawn { cmd := "/bin/sh", args := #["-c", "exit 23"] }
  try
    discard <| ok "observe child exit" (← Native.observeChildExitRaw child.pid)
    discard <| ok "observe retained exit" (← Native.observeChildExitRaw child.pid)
  catch error =>
    discard child.wait
    throw error
  check ((← child.wait) == 23) "observation consumed the child wait right"
  check (Native.waitStatusTerminatedRaw 0) "normal wait status was not terminal"
  check (Native.waitStatusTerminatedRaw ((23 : UInt32) <<< 8)) "nonzero exit status was not terminal"
  check (Native.waitStatusTerminatedRaw 9) "signal exit status was not terminal"
  check (!Native.waitStatusTerminatedRaw 0x137f) "stopped status was terminal"

def main : IO Unit := do
  descriptors
  waitRights
  IO.println "PASS borrowed descriptors, status flags and retained child wait rights"

end ProcessGuard.Test.PosixSupervision

def main : IO Unit := ProcessGuard.Test.PosixSupervision.main
