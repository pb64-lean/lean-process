module

public import ProcessGuard.ChildHost
public import ProcessGuard.Options
public import ProcessGuard.Supervisor

public section

/-! Executable dispatch and user-facing command-line diagnostics. -/

namespace ProcessGuard

private def bestEffortPrint (standardError : Bool) (message : String) : IO Unit := do
  try
    if standardError then IO.eprint message else IO.print message
  catch _ =>
    pure ()

private def programName : IO String := do
  try
    Posix.programName
  catch _ =>
    pure "process_guard"

/-- Parse argv, dispatch one of the two executable modes, and return its exit status. -/
def run (arguments : List String) : IO UInt32 := do
  let program ← programName
  match parseInvocation arguments with
  | .ok (.help mode) =>
      bestEffortPrint false (usage program mode)
      pure 0
  | .ok (.supervisor options) => runSupervisor options
  | .ok (.childHost options) => runChildHost options
  | .error error =>
      bestEffortPrint true (error.message ++ "\n")
      bestEffortPrint true (usage program error.mode)
      pure 2

end ProcessGuard
