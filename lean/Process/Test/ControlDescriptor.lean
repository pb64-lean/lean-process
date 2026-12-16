import Process.Managed
import ProcessGuard.App

/-! A real supervisor, daemon, child-host and workload share this executable. -/

open ProcessGuard ProcessGuard.Posix Process.Managed

private def fail (message : String) : IO α := throw (IO.userError message)

private def checked (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail (strerror error)

private def workload (socket : String) : IO UInt32 := do
  -- File numbers can be reused. Check the socket itself, including any duplicates.
  for entry in ← ("/proc/self/fd" : System.FilePath).readDir do
    match ← readLinkPath entry.path.toString with
    | .ok target =>
        if target == socket.toUTF8 then fail s!"workload inherited control socket on {entry.fileName}"
    | .error error =>
        -- readDir closes its own descriptor before we inspect its entry.
        unless error == Errno.notFound do fail (strerror error)
  return 23

private def daemon (runtime : System.FilePath) : IO UInt32 := do
  let some socket := String.fromUTF8? (← checked (← readLinkPath "/proc/self/fd/3"))
    | fail "missing guard control socket"
  unless socket.startsWith "socket:[" do fail s!"expected control socket on fd 3, got {socket}"
  let app ← IO.appPath
  let client ← Process.Guard.Client.Client.ofDescriptor 3
  let flags ← checked (← Native.fcntlGetRaw 3 Constants.fGetFd)
  unless (flags &&& Constants.fdCloexec) != 0 do
    fail "control descriptor lacks FD_CLOEXEC immediately after adoption"
  let direct ← IO.Process.spawn { cmd := app.toString, args := #["--workload", socket] }
  let exitCode ← direct.wait
  unless exitCode == 23 do fail s!"directly spawned workload exited {exitCode}"
  let spec : Spec := {
    childHost := app
    command := #[app.toString, "--workload", socket]
    cwd := runtime
    runtimeDirectory := runtime
    stdoutLog := runtime / "stdout"
    stderrLog := runtime / "stderr"
  }
  let managed ← match ← ({ client } : Launcher).launch spec with
    | .ok handle => pure handle
    | .error error => fail s!"launch failed: {repr error}"
  match ← managed.await with
  | .error error => fail s!"await failed: {repr error}"
  | .ok result =>
      unless result.exitCode == 23 do
        fail s!"workload exited {result.exitCode}: {← IO.FS.readFile spec.stderrLog}"
  if let .error error ← client.ping then fail s!"lost guard control after launch: {error}"
  -- Let daemon exit close the socket, so EOF does not request early shutdown.
  return 0

private def supervisor : IO UInt32 :=
  IO.FS.withTempDir fun runtime => do
    setPrivateUmask
    let source := runtime / "source"
    IO.FS.writeFile source "bootstrap"
    let descriptor ← checked (← Native.openRaw source.toString
      (Constants.oRdonly ||| Constants.oCloexec ||| Constants.oNofollow) 0)
    IO.FS.removeFile source
    ProcessGuard.run ["--control-fd", "3", "--bootstrap-fd", toString descriptor,
      "--credential-directory", runtime.toString, "--", (← IO.appPath).toString,
      "--daemon", runtime.toString]

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--supervisor"] => supervisor
  | ["--daemon", runtime] => daemon runtime
  | "child-host" :: _ => ProcessGuard.run arguments
  | ["--workload", socket] => workload socket
  | [] =>
      -- A fresh child can detach into the supervisor's own session.
      let guard ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--supervisor"] }
      guard.wait
  | _ => fail "unexpected test arguments"
