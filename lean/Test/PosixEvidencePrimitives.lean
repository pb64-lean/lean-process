import ProcessGuard.Posix

/-!
# POSIX read-only-custody evidence primitives

Exercise the extended no-follow metadata snapshot (group, nanosecond
modification/change stamps), symbolic-link target reads, and the real-uid
`access(2)` writability probe against real files, so the C packing layout and
its Lean decoding are pinned by observation rather than by construction.
-/

namespace ProcessGuard.Test.PosixEvidencePrimitives

open ProcessGuard.Posix Process.Effect

-- A live leader, a poll error or invalid events cannot authorize release.
-- Even after exit, a separate group-scoped probe is required.
example : Executes (PidfdEffects.probe 7)
    [⟨_, .pollExit 7, .ok 0⟩] (.ok true) := .call .done

example : Executes (PidfdEffects.probe 7)
    [⟨_, .pollExit 7, .error Errno.interrupted⟩] (.error Errno.interrupted) := .call .done

example : Executes (PidfdEffects.probe 7)
    [⟨_, .pollExit 7, .ok (Constants.pollIn ||| Constants.pollInvalid)⟩] (.error Errno.io) :=
  .call .done

example : Executes (PidfdEffects.probe 7)
    [⟨_, .pollExit 7, .ok (Constants.pollIn ||| Constants.pollHangup)⟩,
     ⟨_, .send 7 0 Constants.pidfdSignalProcessGroup, .error Errno.noSuchProcess⟩] (.ok false) :=
  .call (.call .done)

private def fail (detail : String) : IO α :=
  throw (IO.userError detail)

private def expect (condition : Bool) (detail : String) : IO Unit :=
  unless condition do fail detail

private def expectEq [BEq α] [Repr α]
    (actual expected : α) (detail : String) : IO Unit :=
  unless actual == expected do
    fail s!"{detail}: expected {repr expected}, got {repr actual}"

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label} failed: {strerror error}"

private def makeSymlink (target linkPath : String) : IO Unit :=
  discard <| IO.Process.run {
    cmd := "/bin/ln"
    args := #["-s", target, linkPath]
  }

/-- Well below any current stamp, far above any second- or millisecond scale. -/
private def nanosecondFloor : UInt64 := 1_600_000_000_000_000_000

private def testSnapshotEvidenceFields : IO Unit :=
  IO.FS.withTempDir fun root => do
    let file := root / "evidence-file"
    IO.FS.writeFile file "one"
    let fileStat ← fromSys "stat created file"
      (← statPathNoFollow file.toString)
    let rootStat ← fromSys "stat parent directory"
      (← statPathNoFollow root.toString)
    expect fileStat.isRegularFile "created file was not classified regular"
    expect rootStat.isDirectory "temporary root was not classified directory"
    expectEq fileStat.uid (UInt64.ofNat (← Native.geteuidRaw).toNat)
      "created file uid differed from the effective uid"
    expectEq fileStat.gid rootStat.gid
      "created file gid differed from its parent directory gid"
    expectEq fileStat.sizeBits 3 "created file size was not observed"
    expect (fileStat.modifiedNanos > nanosecondFloor)
      "modification stamp is not nanosecond-scaled"
    expect (fileStat.changedNanos > nanosecondFloor)
      "change stamp is not nanosecond-scaled"

    IO.sleep 50
    IO.FS.writeFile file "two-bytes!"
    let rewritten ← fromSys "stat rewritten file"
      (← statPathNoFollow file.toString)
    expectEq rewritten.identity fileStat.identity
      "rewriting in place changed the stable identity"
    expect (rewritten.modifiedNanos > fileStat.modifiedNanos)
      "modification stamp did not advance across a rewrite"
    expect (rewritten.changedNanos > fileStat.changedNanos)
      "change stamp did not advance across a rewrite"

    IO.sleep 50
    IO.setAccessRights file { user := { read := true, write := true } }
    let chmodded ← fromSys "stat chmodded file"
      (← statPathNoFollow file.toString)
    expectEq chmodded.modifiedNanos rewritten.modifiedNanos
      "chmod moved the modification stamp"
    expect (chmodded.changedNanos > rewritten.changedNanos)
      "chmod did not advance the change stamp"

private def testDescriptorRelativeSnapshotAgrees : IO Unit :=
  IO.FS.withTempDir fun root => do
    IO.FS.writeFile (root / "child") "payload"
    let (directory, _) ← fromSys "open snapshot test directory"
      (← openDirectoryWithIdentity root.toString)
    try
      let atSnapshot ← fromSys "stat child through descriptor"
        (← statEntryAtBytesNoFollow directory "child".toUTF8)
      let pathSnapshot ← fromSys "stat child through pathname"
        (← statPathNoFollow (root / "child").toString)
      expectEq atSnapshot pathSnapshot
        "descriptor-relative and pathname snapshots disagreed"
      match ← statEntryAtBytesNoFollow directory "no-such-child".toUTF8 with
      | .ok _ => fail "descriptor-relative snapshot of an absent child succeeded"
      | .error error =>
          expectEq error Errno.notFound
            "absent descriptor-relative child misreported"
    catch error =>
      discard <| closeLinuxConsumed directory
      throw error
    discard <| closeLinuxConsumed directory

private def testReadLinkTargets : IO Unit :=
  IO.FS.withTempDir fun root => do
    let shortTarget := "evidence-target"
    let longTarget := "".pushn 'a' 300
    makeSymlink shortTarget (root / "short-link").toString
    makeSymlink longTarget (root / "long-link").toString
    let shortBytes ← fromSys "read short link"
      (← readLinkPath (root / "short-link").toString)
    expectEq (String.fromUTF8? shortBytes) (some shortTarget)
      "short link target bytes changed"
    let longBytes ← fromSys "read long link"
      (← readLinkPath (root / "long-link").toString)
    expectEq (String.fromUTF8? longBytes) (some longTarget)
      "long link target bytes changed"
    let linkStat ← fromSys "stat short link"
      (← statPathNoFollow (root / "short-link").toString)
    expect linkStat.isSymbolicLink "created link was not classified symbolic"
    expectEq linkStat.sizeBits (UInt64.ofNat shortTarget.utf8ByteSize)
      "link size did not carry its target byte length"

    IO.FS.writeFile (root / "plain") ""
    match ← readLinkPath (root / "plain").toString with
    | .ok _ => fail "reading a regular file as a link succeeded"
    | .error error =>
        expectEq error Errno.invalidArgument
          "non-link readlink did not distinguish EINVAL"
    match ← readLinkPath (root / "missing").toString with
    | .ok _ => fail "reading an absent link succeeded"
    | .error error =>
        expectEq error Errno.notFound
          "absent readlink did not distinguish ENOENT"

    -- Kernel-synthesized links report a zero `lstat` size, so this exercises
    -- the floor-then-double buffer policy against a live magic link.
    let exeBytes ← fromSys "read /proc/self/exe" (← readLinkPath "/proc/self/exe")
    expect (!exeBytes.isEmpty && exeBytes[0]! == 47)
      "magic-link target was not an absolute path"

private def testIsWritablePath : IO Unit :=
  IO.FS.withTempDir fun root => do
    let file := root / "writable-file"
    IO.FS.writeFile file "w"
    expect (← fromSys "probe owner-writable file"
        (← isWritablePath file.toString))
      "owner-writable file reported unwritable"
    expect (← fromSys "probe owned directory"
        (← isWritablePath root.toString))
      "owned directory reported unwritable"
    expect (!(← fromSys "probe absent path"
        (← isWritablePath (root / "absent").toString)))
      "absent path reported writable"
    -- access(2) answers for the real uid, and root passes every mode check,
    -- so the permission-denied mapping is only observable unprivileged.
    if (← Native.geteuidRaw) != 0 then
      IO.setAccessRights file { user := { read := true } }
      expect (!(← fromSys "probe read-only file"
          (← isWritablePath file.toString)))
        "read-only file reported writable"
      IO.setAccessRights file { user := { read := true, write := true } }

private def testWaitStatus : IO Unit := do
  -- Linux waitpid status words for SIGSTOP, SIGCONT, exit(23) and SIGKILL.
  expect (!Native.waitStatusTerminatedRaw 0x137f) "stop was reported as exit"
  expect (!Native.waitStatusTerminatedRaw 0xffff) "continuation was reported as exit"
  expect (Native.waitStatusTerminatedRaw 0x1700) "normal exit was missed"
  expect (Native.waitStatusTerminatedRaw 9) "signal termination was missed"

def run : IO Unit := do
  testWaitStatus
  testSnapshotEvidenceFields
  testDescriptorRelativeSnapshotAgrees
  testReadLinkTargets
  testIsWritablePath
  IO.println "POSIX evidence primitive tests passed"

end ProcessGuard.Test.PosixEvidencePrimitives

def main : IO Unit :=
  ProcessGuard.Test.PosixEvidencePrimitives.run
