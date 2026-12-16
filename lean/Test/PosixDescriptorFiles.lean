import ProcessGuard.Posix
import ProcessGuard.Credentials

/-!
# Descriptor-relative regular-file primitives

Exercise the empty-input policy split and the owner-executable mode transition
through retained descriptors.  The tests inspect `fstat(2)` directly so the
permission assertion does not race through a second pathname lookup.
-/

namespace ProcessGuard.Test.PosixDescriptorFiles

open ProcessGuard.Posix

private def privateDirectoryRights : IO.FileRight := {
  user := { read := true, write := true, execution := true }
}

private def worldReadableDirectoryRights : IO.FileRight := {
  user := { read := true, write := true, execution := true }
  group := { read := true, execution := true }
  other := { read := true, execution := true }
}

private def fail (message : String) : IO α :=
  throw (IO.userError message)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do fail message

private def expectEq [BEq α] [Repr α]
    (actual expected : α) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {repr expected}, got {repr actual}"

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label} failed: {strerror error}"

private def closeChecked (label : String) (descriptor : Fd) : IO Unit := do
  discard <| fromSys label (← close descriptor)

private partial def readExact
    (label : String) (descriptor : Fd) (remaining : Nat)
    (bytes : ByteArray := ByteArray.empty) : IO ByteArray := do
  if remaining == 0 then
    match ← read descriptor 1 with
    | .error error =>
        if error == Errno.interrupted then
          readExact label descriptor remaining bytes
        else
          fail s!"{label} trailing read failed: {strerror error}"
    | .ok trailing =>
        if trailing.isEmpty then pure bytes
        else fail s!"{label} returned more bytes than its observed size"
  else
    match ← read descriptor (UInt32.ofNat remaining) with
    | .error error =>
        if error == Errno.interrupted then
          readExact label descriptor remaining bytes
        else
          fail s!"{label} read failed: {strerror error}"
    | .ok chunk =>
        if chunk.isEmpty || chunk.size > remaining then
          fail s!"{label} returned fewer bytes than its observed size"
        else
          readExact label descriptor (remaining - chunk.size) (bytes ++ chunk)

private def descriptorPermissions (descriptor : Fd) : IO UInt64 := do
  let values ← fromSys "inspect descriptor metadata"
    (← ProcessGuard.Posix.Native.fstatRaw descriptor)
  let some mode := values[0]?
    | fail "descriptor metadata omitted its mode"
  pure (mode &&& ProcessGuard.Posix.Constants.allPermissionBits)

private def withPrivateDirectory
    (action : System.FilePath → Fd → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun root => do
    setPrivateUmask
    IO.setAccessRights root privateDirectoryRights
    let directory ← fromSys "open descriptor test directory"
      (← openPrivateDirectory root.toString)
    try
      action root directory
    catch error =>
      discard <| closeLinuxConsumed directory
      throw error
    match ← closeLinuxConsumed directory with
    | .consumed none => pure ()
    | .consumed (some diagnostic) =>
        fail s!"close descriptor test directory failed: {strerror diagnostic}"
    | .notInvoked error =>
        fail s!"close descriptor test directory was not invoked: {strerror error}"

private def testLinuxNonblockingConstant : IO Unit :=
  expectEq ProcessGuard.Posix.Constants.oNonblock (0x00000800 : Int32)
    "Linux O_NONBLOCK ABI value changed"

private def testDirectoryAndNoFollowFlags : IO Unit :=
  withPrivateDirectory fun root _ => do
    let path := (root / "lock").toString
    let lock ← fromSys "create lifetime lock" (← acquireLifetimeLock path)
    closeChecked "close lifetime lock" lock
    match ← Native.openRaw path (Constants.oDirectory ||| Constants.oCloexec) 0 with
    | .error _ => pure ()
    | .ok descriptor =>
        closeChecked "close unexpected regular file" descriptor
        fail "O_DIRECTORY allowed a regular file"
    let link := (root / "lock-link").toString
    discard <| IO.Process.run { cmd := "/bin/ln", args := #["-s", "lock", link] }
    match ← acquireLifetimeLock link with
    | .error _ => pure ()
    | .ok descriptor =>
        closeChecked "close unexpected lock" descriptor
        fail "lifetime lock followed a final symlink"

private def testCredentialCleanupPreservesHeldLock : IO Unit :=
  withPrivateDirectory fun root directory => do
    -- Exercise the cleanup used by a poisoned generation with a live lock
    -- inode present among the entries, independently of startup validation.
    let path := (root / "lifetime.lock").toString
    let lock ← fromSys "hold lifetime lock" (← acquireLifetimeLock path)
    try
      let identity ← fromSys "identify held lock" (← descriptorIdentity lock)
      IO.FS.writeFile (root / "secret") "present"
      clearRuntimeCredentials directory (some lock)
      expect (!(← (root / "secret").pathExists)) "credential cleanup retained a secret"
      expect (← fromSys "identify retained lock" (← regularFilePathMatchesIdentity path identity))
        "credential cleanup removed the held lock inode"
      match ← acquireLifetimeLock path with
      | .error error => expectEq error Errno.wouldBlock "unexpected lock contention error"
      | .ok successor =>
          closeChecked "close unexpected successor" successor
          fail "a successor acquired the lock during generation retention"
    finally
      closeChecked "release held lock" lock

private def testFlushFailureStillReplacesHandle : IO Unit := do
  let handle ← IO.FS.Handle.mk "/dev/full" .write
  handle.write "buffered".toUTF8
  match ← flushAndCloseWriteHandle closeWriteHandle handle with
  | .ok () => fail "half-close lost the buffered write error"
  | .error error => expectEq error Errno.noSpace "wrong flush error"
  -- The same FILE must now refer to /dev/null, including after a failed flush.
  handle.write "discard".toUTF8
  handle.flush
  discard <| fromSys "retry half-close" (← closeWriteHandle handle)

private def testOpaqueBootstrapName : IO Unit :=
  withPrivateDirectory fun _ directory => do
    let payload := ByteArray.mk #[0, 255, 10, 34]
    let staged ← fromSys "create bootstrap source" (← openBootstrapOutput directory "source")
    try
      discard <| fromSys "write bootstrap source" (← writeAll staged payload)
    finally
      closeChecked "close staged source" staged
    let (source, _) ← fromSys "open bootstrap source" (← openBootstrapInput directory 64 "source")
    try
      discard <| fromSys "unlink bootstrap source" (← unlinkAt directory "source")
      discard <| fromSys "materialize named opaque bootstrap"
        (← materializeBootstrap source directory "config.bin")
    finally
      closeChecked "close bootstrap source" source
    let (input, size) ← fromSys "open named opaque bootstrap"
      (← openBootstrapInput directory 64 "config.bin")
    try
      expectEq size 4 "bootstrap length changed"
      expectEq (← readExact "bootstrap" input 4).data payload.data "bootstrap bytes changed"
    finally
      closeChecked "close named bootstrap" input
    match ← openBootstrapOutput directory "../escape" with
    | .error error => expectEq error Errno.invalidArgument "wrong bootstrap-name rejection"
    | .ok descriptor =>
        closeChecked "close unexpected bootstrap descriptor" descriptor
        fail "bootstrap output accepted a multi-component name"

private def testBoundedRegularInputAllowsEmpty : IO Unit :=
  withPrivateDirectory fun root directory => do
    let output ← fromSys "create empty regular input"
      (← openPrivateOutputAt directory "empty")
    let expectedIdentity ← fromSys "capture empty regular input identity"
      (← descriptorIdentity output)
    closeChecked "close empty regular input output" output

    match ← openBoundedRegularInputAt directory "empty" 64 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "strict bounded regular input changed empty-file rejection"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "strict bounded regular input accepted an empty file"

    let (input, size, identity) ← fromSys "open empty bounded regular input"
      (← openBoundedRegularInputAtAllowEmpty directory "empty" 64)
    expectEq size 0 "empty bounded regular input reported a nonzero size"
    expectEq identity expectedIdentity
      "empty bounded regular input changed descriptor identity"
    let stat ← fromSys "inspect empty bounded regular input" (← statDescriptor input)
    expect stat.isRegularFile "descriptor metadata did not report a regular file"
    expectEq stat.sizeBits size "descriptor metadata reported a different size"
    expectEq stat.identity identity "descriptor metadata reported a different identity"
    let bytes ← fromSys "read empty bounded regular input" (← read input 1)
    expect bytes.isEmpty "empty bounded regular input returned payload bytes"
    closeChecked "close empty bounded regular input" input

    match ← openBoundedRegularInputAtAllowEmpty directory "empty" 0 with
    | .error error =>
        expectEq error Errno.invalidArgument
          "empty bounded regular input accepted a zero bound"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "empty bounded regular input opened with a zero bound"

    let oversized ← fromSys "create oversized regular input"
      (← openPrivateOutputAt directory "oversized")
    discard <| fromSys "write oversized regular input"
      (← writeAll oversized "AB".toUTF8)
    closeChecked "close oversized regular input output" oversized
    match ← openBoundedRegularInputAtAllowEmpty directory "oversized" 1 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "empty-capable bounded input changed oversize rejection"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "empty-capable bounded input accepted an oversized file"

    IO.FS.createDir (root / "directory")
    match ← openBoundedRegularInputAtAllowEmpty directory "directory" 64 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "empty-capable bounded input changed non-regular rejection"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "empty-capable bounded input accepted a directory"

    match ← openBoundedRegularInputAtAllowEmpty directory "../escape" 64 with
    | .error error =>
        expectEq error Errno.invalidArgument
          "empty-capable bounded input accepted a non-flat name"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "empty-capable bounded input escaped its retained directory"

private def expectPathRejectionWithoutLeak
    (label controlPath rejectedPath : String) (maximumBytes : UInt64)
    (expectedError : Option Errno) : IO Unit := do
  let (before, _, _) ← fromSys s!"open {label} descriptor-leak control"
    (← openBoundedRegularInputPathAllowEmpty controlPath maximumBytes)
  closeChecked s!"close {label} descriptor-leak control" before

  match ← openBoundedRegularInputPathAllowEmpty rejectedPath maximumBytes with
  | .error error =>
      match expectedError with
      | some expected =>
          expectEq error expected s!"{label} changed rejection classification"
      | none => pure ()
  | .ok (descriptor, _, _) =>
      discard <| closeLinuxConsumed descriptor
      fail s!"{label} unexpectedly opened"

  let (after, _, _) ← fromSys s!"reopen {label} descriptor-leak control"
    (← openBoundedRegularInputPathAllowEmpty controlPath maximumBytes)
  try
    expectEq after before s!"{label} leaked its rejected descriptor"
  catch error =>
    discard <| closeLinuxConsumed after
    throw error
  closeChecked s!"close reopened {label} descriptor-leak control" after

private def testBoundedRegularInputPathAllowsEmpty : IO Unit :=
  withPrivateDirectory fun root directory => do
    let emptyOutput ← fromSys "create empty path input"
      (← openPrivateOutputAt directory "path-empty")
    let emptyIdentity ← fromSys "capture empty path input identity"
      (← descriptorIdentity emptyOutput)
    closeChecked "close empty path input output" emptyOutput

    let emptyPath := (root / "path-empty").toString
    let (emptyInput, emptySize, openedEmptyIdentity) ←
      fromSys "open empty bounded path input"
        (← openBoundedRegularInputPathAllowEmpty emptyPath 64)
    expectEq emptySize 0 "empty bounded path input reported a nonzero size"
    expectEq openedEmptyIdentity emptyIdentity
      "empty bounded path input changed descriptor identity"
    let emptyBytes ← fromSys "read empty bounded path input" (← read emptyInput 1)
    expect emptyBytes.isEmpty "empty bounded path input returned payload bytes"
    closeChecked "close empty bounded path input" emptyInput

    let payload := "bounded path payload\n".toUTF8
    let boundedOutput ← fromSys "create nonempty path input"
      (← openPrivateOutputAt directory "path-bounded")
    discard <| fromSys "write nonempty path input"
      (← writeAll boundedOutput payload)
    let boundedIdentity ← fromSys "capture nonempty path input identity"
      (← descriptorIdentity boundedOutput)
    closeChecked "close nonempty path input output" boundedOutput

    let boundedPath := (root / "path-bounded").toString
    let (boundedInput, boundedSize, openedBoundedIdentity) ←
      fromSys "open nonempty bounded path input"
        (← openBoundedRegularInputPathAllowEmpty boundedPath 64)
    expectEq boundedSize (UInt64.ofNat payload.size)
      "nonempty bounded path input reported the wrong size"
    expectEq openedBoundedIdentity boundedIdentity
      "nonempty bounded path input changed descriptor identity"
    expect (← fromSys "bind nonempty bounded path input"
      (← regularFilePathMatchesIdentity boundedPath openedBoundedIdentity))
      "nonempty bounded path input did not bind back to its pathname"
    let boundedBytes ← readExact "read nonempty bounded path input"
      boundedInput payload.size
    expect (boundedBytes == payload)
      "nonempty bounded path input changed its payload bytes"
    closeChecked "close nonempty bounded path input" boundedInput

    match ← openBoundedRegularInputPathAllowEmpty boundedPath 0 with
    | .error error =>
        expectEq error Errno.invalidArgument
          "bounded path input accepted a zero bound"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "bounded path input opened with a zero bound"

    match ← openBoundedRegularInputPathAllowEmpty
        (boundedPath ++ "\u0000suffix") 64 with
    | .error error =>
        expectEq error Errno.invalidArgument
          "bounded path input accepted an embedded-NUL path"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "bounded path input opened an embedded-NUL path"

    match ← openBoundedRegularInputPathAllowEmpty boundedPath
        (Constants.signedInt64Max + 1) with
    | .error error =>
        expectEq error Errno.invalidArgument
          "bounded path input accepted a bound beyond signed off_t"
    | .ok (descriptor, _, _) =>
        discard <| closeLinuxConsumed descriptor
        fail "bounded path input opened beyond the signed off_t bound"

    let controlOutput ← fromSys "create path rejection control"
      (← openPrivateOutputAt directory "path-control")
    discard <| fromSys "write path rejection control"
      (← writeAll controlOutput "C".toUTF8)
    closeChecked "close path rejection control output" controlOutput
    let controlPath := (root / "path-control").toString

    let oversizedOutput ← fromSys "create oversized path input"
      (← openPrivateOutputAt directory "path-oversized")
    discard <| fromSys "write oversized path input"
      (← writeAll oversizedOutput "AB".toUTF8)
    closeChecked "close oversized path input output" oversizedOutput
    expectPathRejectionWithoutLeak "oversized bounded path input" controlPath
      (root / "path-oversized").toString 1 (some Errno.permissionDenied)

    IO.FS.createDir (root / "path-directory")
    expectPathRejectionWithoutLeak "directory bounded path input" controlPath
      (root / "path-directory").toString 64 (some Errno.permissionDenied)

    discard <| IO.Process.run {
      cmd := "/bin/ln"
      args := #["-s", boundedPath, (root / "path-link").toString]
    }
    expect (!(← fromSys "reject symlink identity binding"
      (← regularFilePathMatchesIdentity (root / "path-link").toString
        boundedIdentity)))
      "regular path identity binding followed a final symlink"
    expectPathRejectionWithoutLeak "symlink bounded path input" controlPath
      (root / "path-link").toString 64 none

private def testDescriptorChmod700 : IO Unit :=
  withPrivateDirectory fun _ directory => do
    let descriptor ← fromSys "create private executable"
      (← openPrivateOutputAt directory "tool")
    let identity ← fromSys "capture private executable identity"
      (← descriptorIdentity descriptor)
    expectEq (← descriptorPermissions descriptor)
      (UInt64.ofNat ProcessGuard.Posix.Constants.privateFileMode.toNat)
      "new private tool did not begin at mode 0600"
    match ← validateExactPrivateExecutableFile descriptor identity 0 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "executable validator changed pre-publication mode rejection"
    | .ok () => fail "executable validator accepted mode 0600"
    discard <| fromSys "chmod private executable to 0700"
      (← fchmod700 descriptor)
    expectEq (← descriptorPermissions descriptor)
      (UInt64.ofNat
        ProcessGuard.Posix.Constants.privateExecutableFileMode.toNat)
      "descriptor chmod did not publish exact mode 0700"
    discard <| fromSys "validate exact private executable"
      (← validateExactPrivateExecutableFile descriptor identity 0)
    match ← validateExactPrivateExecutableFile descriptor identity 1 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "executable validator changed size-mismatch rejection"
    | .ok () => fail "executable validator accepted the wrong byte size"
    match ← validateExactPrivateFile descriptor identity 0 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "private-file validator changed executable-mode rejection"
    | .ok () => fail "private-file validator accepted mode 0700"
    closeChecked "close private executable" descriptor

    match ← fchmod700 descriptor with
    | .error _ => pure ()
    | .ok () => fail "descriptor chmod accepted a closed descriptor"

    let invalid := ProcessGuard.Posix.Constants.cIntMax + 1
    match ← fchmod700 invalid with
    | .error error =>
        expectEq error Errno.invalidArgument
          "descriptor chmod changed invalid-range classification"
    | .ok () => fail "descriptor chmod accepted an out-of-range descriptor"
    match ← validateExactPrivateExecutableFile invalid identity 0 with
    | .error error =>
        expectEq error Errno.invalidArgument
          "executable validator changed invalid-range classification"
    | .ok () => fail "executable validator accepted an out-of-range descriptor"

private def testModeNeutralDirectoryOpenAt : IO Unit :=
  withPrivateDirectory fun root directory => do
    for invalidName in
        ["", ".", "..", "../escape", "nested/child", "bad\u0000suffix"] do
      match ← openDirectoryAt directory invalidName with
      | .error error =>
          expectEq error Errno.invalidArgument
            "mode-neutral directory open accepted an invalid flat name"
      | .ok (opened, _) =>
          discard <| closeLinuxConsumed opened
          fail "mode-neutral directory open accepted an invalid flat name"

    let invalidDescriptor := ProcessGuard.Posix.Constants.cIntMax + 1
    match ← openDirectoryAt invalidDescriptor "child" with
    | .error error =>
        expectEq error Errno.invalidArgument
          "mode-neutral directory open accepted an invalid parent descriptor"
    | .ok (opened, _) =>
        discard <| closeLinuxConsumed opened
        fail "mode-neutral directory open accepted an invalid parent descriptor"

    let ordinaryFile ← fromSys "create non-directory fixture"
      (← openPrivateOutputAt directory "ordinary-file")
    closeChecked "close non-directory fixture" ordinaryFile
    match ← openDirectoryAt directory "ordinary-file" with
    | .error _ => pure ()
    | .ok (opened, _) =>
        discard <| closeLinuxConsumed opened
        fail "mode-neutral directory open accepted a regular file"

    let child := root / "third-party"
    IO.FS.createDir child
    IO.setAccessRights child worldReadableDirectoryRights

    let (descriptor, identity) ← fromSys "open mode-neutral child"
      (← openDirectoryAt directory "third-party")
    try
      expect (← fromSys "match mode-neutral child identity"
        (← directoryAtMatches directory "third-party" identity))
        "descriptor-relative mode-neutral directory identity changed"

      match ← openPrivateDirectoryAt directory "third-party" with
      | .error error =>
          expectEq error Errno.permissionDenied
            "private open accepted a world-readable directory"
      | .ok (opened, _) =>
          discard <| closeLinuxConsumed opened
          fail "private open accepted a world-readable directory"

      discard <| fromSys "harden adopted directory" (← fchmod700 descriptor)
    catch error =>
      discard <| closeLinuxConsumed descriptor
      throw error
    closeChecked "close hardened adopted directory" descriptor
    let (hardened, hardenedIdentity) ← fromSys "open hardened private child"
      (← openPrivateDirectoryAt directory "third-party")
    try
      expectEq hardenedIdentity identity
        "hardening changed the adopted directory identity"
      IO.FS.rename child (root / "third-party-old")
      IO.FS.createDir child
      IO.setAccessRights child privateDirectoryRights
      expect (← fromSys "retain adopted directory after path replacement"
        (← retainedDirectoryMatches hardened identity))
        "retained adopted descriptor changed after path replacement"
      expect (!(← fromSys "reject replaced mode-neutral child"
        (← directoryAtMatches directory "third-party" identity)))
        "descriptor-relative identity check accepted a replacement directory"
    catch error =>
      discard <| closeLinuxConsumed hardened
      throw error
    closeChecked "close hardened adopted directory" hardened

    discard <| IO.Process.run {
      cmd := "/bin/ln"
      args := #["-s", "third-party", (root / "directory-link").toString]
    }
    match ← openDirectoryAt directory "directory-link" with
    | .error _ => pure ()
    | .ok (opened, _) =>
        discard <| closeLinuxConsumed opened
        fail "mode-neutral descriptor open followed a final symlink"

def run : IO Unit := do
  testLinuxNonblockingConstant
  testDirectoryAndNoFollowFlags
  testCredentialCleanupPreservesHeldLock
  testFlushFailureStillReplacesHandle
  testOpaqueBootstrapName
  testBoundedRegularInputAllowsEmpty
  testBoundedRegularInputPathAllowsEmpty
  testDescriptorChmod700
  testModeNeutralDirectoryOpenAt
  IO.println "POSIX descriptor file tests passed"

end ProcessGuard.Test.PosixDescriptorFiles

def main : IO Unit :=
  ProcessGuard.Test.PosixDescriptorFiles.run
