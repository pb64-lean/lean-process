module

public import ProcessGuard.Posix.Constants
public import ProcessGuard.Posix.Types
public import Std.Async.Signal

public section

/-!
# Termination-signal observation

Lean's libuv-backed signal waiters provide the async-signal-safe native
mechanism.  Policy remains here: exactly HUP, INT, QUIT, and TERM are armed as
repeating waiters. Only the first notification from each waiter competes to
resolve the shared promise. Keeping the waiters active also catches repeated
signals throughout termination and cleanup. Lean's runtime ignores SIGPIPE.
-/

namespace ProcessGuard.Posix.Signals

open Std.Async

private structure InstalledSignals where
  caught : IO.Promise UInt32
  waiters : Array Signal.Waiter
  tasks : Array (AsyncTask Unit)

private initialize installedSignals : IO.Ref (Option InstalledSignals) ← IO.mkRef none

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
  | .noSuchThing _ code _ => if code == 0 then Constants.eio else code
  | .interrupted _ code _
  | .noFileOrDirectory _ code _ => if code == 0 then Constants.eio else code
  | .unexpectedEof
  | .userError _ => Constants.eio

private def stopAll (waiters : Array Signal.Waiter) : IO Unit := do
  for waiter in waiters do
    try waiter.stop catch _ => pure ()

private def arm
    (caught : IO.Promise UInt32) (signal : Signal) (number : UInt32) :
    IO (Signal.Waiter × AsyncTask Unit) := do
  let waiter ← Signal.Waiter.mk signal true
  let received ← waiter.wait
  let task ← AsyncTask.mapIO (x := received) fun _ => caught.resolve number
  pure (waiter, task)

/-- Install the four process-guard termination waiters once. -/
def install : IO (SysResult Unit) := do
  if (← installedSignals.get).isSome then
    pure (.ok ())
  else
    let caught ← IO.Promise.new
    let mut waiters : Array Signal.Waiter := #[]
    let mut tasks : Array (AsyncTask Unit) := #[]
    try
      for (signal, number) in #[
          (Signal.sighup, Constants.signalHangup.toUInt32),
          (Signal.sigint, Constants.signalInterrupt.toUInt32),
          (Signal.sigquit, Constants.signalQuit.toUInt32),
          (Signal.sigterm, Constants.signalTerminate.toUInt32)] do
        let (waiter, task) ← arm caught signal number
        waiters := waiters.push waiter
        tasks := tasks.push task
      installedSignals.set (some { caught, waiters, tasks })
      pure (.ok ())
    catch error =>
      stopAll waiters
      pure (.error (errnoOfIOError error))

/-- Return zero until a termination signal arrives, then retain the first one. -/
def caught : IO UInt32 := do
  match ← installedSignals.get with
  | none => pure 0
  | some installed =>
      if ← installed.caught.isResolved then
        pure installed.caught.result!.get
      else
        pure 0

end ProcessGuard.Posix.Signals
