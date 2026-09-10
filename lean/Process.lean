module

public import Process.Managed
import all Process.Managed

public section

/-! Managed child processes with explicit ownership and process-group custody. -/
namespace Process

export Process.Managed
  (Spec Launcher Handle Result Error LaunchError LaunchCleanupOwner Sink Hooks EnvironmentPolicy)

def launch (launcher : Launcher) (spec : Spec) : IO (Except LaunchError Handle) :=
  launcher.launch spec

def await (handle : Handle) : IO (Except Error Result) := handle.await
def tryAwait (handle : Handle) : IO (Except Error (Option Result)) := handle.tryAwait
def terminate (handle : Handle) : IO (Except Error Result) := handle.terminate
def writeStdin (handle : Handle) (bytes : ByteArray) (flush := true) : IO (Except Error Unit) :=
  handle.writeStdin bytes flush
def closeStdin (handle : Handle) : IO (Except Error Unit) := handle.closeStdin

end Process
