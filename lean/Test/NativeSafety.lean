module

import all ProcessGuard.Posix.Native

/-! Exercise the public raw bindings directly, including aliases of closed resources. -/

open ProcessGuard.Posix

-- A machine word cannot construct a handle, and handle kinds are distinct.
#guard_msgs (drop info) in
#check_failure Native.closedirRaw (0 : USize)
#guard_msgs (drop info) in
#check_failure fun (attrs : SpawnAttributes) => Native.spawnFileActionsDestroy attrs

private def checked (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label} returned errno {error}")

private def expectInvalid (label : String) (result : SysResult α) : IO Unit :=
  match result with
  | .error error =>
      unless error == Constants.einval do
        throw (IO.userError s!"{label} returned errno {error}, expected EINVAL")
  | .ok _ => throw (IO.userError s!"{label} unexpectedly succeeded")

private def testBounds : IO Unit := do
  let fd ← checked "open" (← Native.openRaw "/dev/null" Constants.oWronly 0)
  try
    let bytes := "abc".toUTF8
    for (offset, count) in [(4, 0), (3, 1), (1, 3), (0, 4), (1, -1), (-1, 1)] do
      expectInvalid s!"write({offset}, {count})" (← Native.writeRaw fd bytes offset count)
    unless (← checked "exact suffix" (← Native.writeRaw fd bytes 1 2)) == 2 do
      throw (IO.userError "short write")
    unless (← checked "empty suffix" (← Native.writeRaw fd bytes 3 0)) == 0 do
      throw (IO.userError "nonempty write at end")
    for name in [ByteArray.empty, "x".toUTF8] do
      expectInvalid "unterminated path" (← Native.fstatAtTerminatedRaw fd name 0)
    -- F_GETLK takes a pointer on Linux. The integer-only adapter must reject it.
    expectInvalid "fcntl pointer command" (← Native.fcntlSetRaw fd 5 0)
    expectInvalid "non-timeval option" (← Native.setsockoptTimevalRaw fd Constants.solSocket 0 0 0)
    expectInvalid "wrong socket level" (← Native.setsockoptTimevalRaw fd 0 Constants.soSendTimeout 0 0)
  finally
    checked "close" (← Native.closeRaw fd)

private def openDirectory : IO Fd :=
  Native.openRaw "." Constants.oDirectory 0 >>= checked "open directory"

@[noinline] private def dropDirectory (fd : Fd) : IO Unit := do
  discard <| checked "fdopendir" (← Native.fdopendirRaw fd)

private def testDirectory : IO Unit := do
  let fd ← openDirectory
  dropDirectory fd
  if let .ok _ ← Native.fcntlGetRaw fd Constants.fGetFd then
    throw (IO.userError "directory finalizer left its descriptor open")
  let stream ← checked "fdopendir" (← Native.fdopendirRaw (← openDirectory))
  discard <| checked "readdir" (← Native.readdirRaw stream)
  let callers ← (List.range 8).mapM fun _ =>
    IO.asTask (Native.closedirRaw stream) Task.Priority.dedicated
  let mut closes := 0
  for caller in callers do
    match ← IO.ofExcept (← IO.wait caller) with
    | .ok () => closes := closes + 1
    | .error error => expectInvalid "duplicate closedir" (.error error : SysResult Unit)
  unless closes == 1 do throw (IO.userError s!"directory closed {closes} times")
  expectInvalid "readdir after close" (← Native.readdirRaw stream)
  expectInvalid "closedir after close" (← Native.closedirRaw stream)

private def testSpawn : IO Unit := do
  let files ← checked "init actions" (← Native.spawnFileActionsInit)
  let attrs ← checked "init attributes" (← Native.spawnAttributesInit)
  let signals ← checked "init signals" (← Native.signalSetInit)
  checked "add signal" (← Native.signalSetAdd signals Constants.signalPipe)
  checked "default signals" (← Native.spawnAttributesSetSignalDefault attrs signals)
  checked "destroy signals" (← Native.signalSetDestroy signals)
  expectInvalid "destroy signals twice" (← Native.signalSetDestroy signals)
  expectInvalid "mutate closed signals" (← Native.signalSetEmpty signals)
  expectInvalid "use closed signals" (← Native.spawnAttributesSetSignalDefault attrs signals)
  let file := "/dev/null/nonexistent"
  expectInvalid "empty spawn arguments" (← Native.posixSpawnpRaw file files attrs #[] #[])
  expectInvalid "empty exec arguments" (← Native.execvpRaw file #[])
  checked "destroy attributes" (← Native.spawnAttributesDestroy attrs)
  expectInvalid "destroy attributes twice" (← Native.spawnAttributesDestroy attrs)
  expectInvalid "mutate closed attributes" (← Native.spawnAttributesSetFlags attrs 0)
  expectInvalid "spawn with closed attributes" (← Native.posixSpawnpRaw file files attrs #[file] #[])
  checked "destroy actions" (← Native.spawnFileActionsDestroy files)
  expectInvalid "destroy actions twice" (← Native.spawnFileActionsDestroy files)
  expectInvalid "mutate closed actions" (← Native.spawnFileActionsAddClose files 0)
  expectInvalid "spawn with closed actions" (← Native.posixSpawnpRaw file files attrs #[file] #[])

public def main : IO Unit := do
  testBounds
  testDirectory
  testSpawn
