import ProcessGuard.ChildHost

namespace ProcessGuard.Test.ChildHostReady

open ProcessGuard
open ProcessGuard.Posix

private def privateDirectoryRights : IO.FileRight := {
  user := { read := true, write := true, execution := true }
}

private def worldReadableFileRights : IO.FileRight := {
  user := { read := true, write := true }
  group := { read := true }
  other := { read := true }
}

private def fail (message : String) : IO α :=
  throw (IO.userError message)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do fail message

private def expectEq [BEq α] [Repr α]
    (actual expected : α) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {repr expected}, got {repr actual}"

private def expectBytes
    (actual expected : ByteArray) (message : String) : IO Unit := do
  unless actual == expected do
    fail s!"{message}: expected {expected.size} bytes, got {actual.size}"

private def fromSys (label : String) (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => fail s!"{label} failed: {strerror error}"

private def awaitTask (task : Task (Except IO.Error α)) : IO α := do
  IO.ofExcept (← IO.wait task)

private partial def awaitResolved
    (label : String) (promise : IO.Promise Unit) (remaining : Nat := 2_000) :
    IO Unit := do
  if ← promise.isResolved then
    pure ()
  else if remaining == 0 then
    fail s!"timed out waiting for {label}"
  else
    IO.sleep 1
    awaitResolved label promise (remaining - 1)

private partial def readAll
    (descriptor : Fd) (accumulator : ByteArray := ByteArray.empty) :
    IO ByteArray := do
  let bytes ← fromSys "read private ready file" (← read descriptor 128)
  if bytes.isEmpty then
    pure accumulator
  else
    readAll descriptor (accumulator ++ bytes)

private def readPrivate
    (directory : Fd) (name : String) : IO ByteArray := do
  let (descriptor, _) ← fromSys "open private ready file"
    (← openPrivateInputAt directory name 128)
  let bytes ← readAll descriptor
  discard <| fromSys "close private ready file" (← close descriptor)
  pure bytes

private def expectAbsent
    (directory : Fd) (name : String) (message : String) : IO Unit := do
  let present ← fromSys "inspect ready entry"
    (← entryPresentAtNoFollow directory name)
  expect (!present) message

private def expectEmptyPrivateRejected
    (directory : Fd) (name : String) : IO Unit := do
  match ← openPrivateInputAt directory name 128 with
  | .error error =>
      expectEq error Errno.permissionDenied
        "empty private temporary changed its strict-reader rejection"
  | .ok (descriptor, _) =>
      discard <| close descriptor
      fail "strict private reader accepted an empty ready temporary"

private def finishDescriptor
    (descriptor : Fd) (result : SysResult Unit) : IO (SysResult Unit) := do
  let closeResult ← close descriptor
  match result with
  | .error error => pure (.error error)
  | .ok () => pure closeResult

private def rewritePrivateAt
    (directory : Fd) (name : String) (payload : ByteArray) :
    IO (SysResult Unit) := do
  match ← openPrivateReadWriteAt directory name with
  | .error error => pure (.error error)
  | .ok descriptor =>
      let result : SysResult Unit ← do
        match ← seekAbsolute descriptor 0 with
        | .error error => pure (Except.error error)
        | .ok () =>
            match ← writeAll descriptor payload with
            | .error error => pure (Except.error error)
            | .ok () => fsync descriptor
      finishDescriptor descriptor result

private def createPrivateAt
    (directory : Fd) (name : String) (payload : ByteArray) :
    IO (SysResult Unit) := do
  match ← openPrivateOutputAt directory name with
  | .error error => pure (.error error)
  | .ok descriptor =>
      let result : SysResult Unit ← do
        match ← fchmod600 descriptor with
        | .error error => pure (Except.error error)
        | .ok () =>
            match ← writeAll descriptor payload with
            | .error error => pure (Except.error error)
            | .ok () => fsync descriptor
      finishDescriptor descriptor result

private def withPrivateDirectory
    (action : System.FilePath → IO α) : IO α :=
  IO.FS.withTempDir fun root => do
    setPrivateUmask
    IO.setAccessRights root privateDirectoryRights
    action root

/--
Both construction stages are observed without sleeps: the final name must be
absent while the temporary is empty and again after its complete payload has
been fsynced and closed.  Only the no-replace link may make it visible.
-/
def testFinalNameIsAtomicCommitBoundary : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open test runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := "host.ready"
    let readyPath := root / readyName
    let processId : Pid := 4242
    let expected := s!"READY {childHostProtocolVersion} {processId}\n" |>.toUTF8
    let temporaryName ← IO.mkRef (none : Option String)
    let temporaryCreated : IO.Promise Unit ← IO.Promise.new
    let allowWrite : IO.Promise Unit ← IO.Promise.new
    let prepared : IO.Promise Unit ← IO.Promise.new
    let allowPublish : IO.Promise Unit ← IO.Promise.new
    let hooks : ReadyPublicationHooks := {
      afterTemporaryCreated := fun temporary => do
        temporaryName.set (some temporary)
        temporaryCreated.resolve ()
        let some () ← IO.wait allowWrite.result?
          | pure (.error Errno.io)
        pure (.ok ())
      beforePublish := fun _ => do
        prepared.resolve ()
        let some () ← IO.wait allowPublish.result?
          | pure (.error Errno.io)
        pure (.ok ())
    }
    let publication ← IO.asTask
      (publishReadyWithHooks readyPath.toString processId hooks)
      Task.Priority.dedicated

    let stageResult : Except IO.Error Unit ←
      try
        awaitResolved "empty ready temporary" temporaryCreated
        let some temporary ← temporaryName.get
          | fail "ready publisher did not identify its temporary"
        expectAbsent directory readyName
          "final ready name appeared before the payload write"
        expectEmptyPrivateRejected directory temporary

        allowWrite.resolve ()
        awaitResolved "closed ready temporary" prepared
        expectAbsent directory readyName
          "final ready name appeared before the no-replace commit"
        expectBytes (← readPrivate directory temporary) expected
          "prepared ready temporary changed bytes"
        pure (Except.ok ())
      catch error =>
        pure (Except.error error)

    -- Always discharge both hook waits before joining the publisher, including
    -- when an assertion above failed.
    allowWrite.resolve ()
    allowPublish.resolve ()
    let publicationResult ← awaitTask publication
    match stageResult with
    | Except.error error =>
        discard <| close directory
        throw error
    | Except.ok () => pure ()
    match publicationResult with
    | .error error =>
        discard <| close directory
        fail s!"atomic ready publication failed: {strerror error}"
    | .ok () => pure ()

    expectBytes (← readPrivate directory readyName) expected
      "published ready payload changed bytes"
    let some temporary ← temporaryName.get
      | fail "successful ready publisher lost its temporary name"
    expectAbsent directory temporary
      "successful ready publication retained its temporary link"
    discard <| fromSys "close test runtime directory" (← close directory)

def testExistingTamperIsNotReplaced : IO Unit :=
  withPrivateDirectory fun root => do
    let readyName := "host.ready"
    let readyPath := root / readyName
    let tamper := "attacker-controlled\n".toUTF8
    IO.FS.writeBinFile readyPath tamper
    IO.setAccessRights readyPath worldReadableFileRights
    let directory ← fromSys "open tamper runtime directory"
      (← openPrivateDirectory root.toString)
    match ← openPrivateInputAt directory readyName 128 with
    | .error error =>
        expectEq error Errno.permissionDenied
          "wrong-mode ready tamper changed strict-reader rejection"
    | .ok (descriptor, _) =>
        discard <| close descriptor
        fail "strict private reader accepted wrong-mode ready tamper"

    let temporaryName ← IO.mkRef (none : Option String)
    let hooks : ReadyPublicationHooks := {
      beforePublish := fun temporary => do
        temporaryName.set (some temporary)
        pure (.ok ())
    }
    match ← publishReadyWithHooks readyPath.toString 51 hooks with
    | .error error =>
        expectEq error Errno.alreadyExists
          "no-replace ready collision changed errno"
    | .ok () => fail "ready publication replaced an existing tamper entry"
    expectBytes (← IO.FS.readBinFile readyPath) tamper
      "failed ready publication changed the existing tamper bytes"
    let some temporary ← temporaryName.get
      | fail "colliding ready publisher did not reach its commit point"
    expectAbsent directory temporary
      "colliding ready publication leaked its private temporary"
    discard <| fromSys "close tamper runtime directory" (← close directory)

def testPreCommitFailureCleansTemporary : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open failure runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := "host.ready"
    let temporaryName ← IO.mkRef (none : Option String)
    let hooks : ReadyPublicationHooks := {
      beforePublish := fun temporary => do
        temporaryName.set (some temporary)
        pure (.error Errno.noSpace)
    }
    match ← publishReadyWithHooks (root / readyName).toString 52 hooks with
    | .error error =>
        expectEq error Errno.noSpace
          "injected pre-commit failure changed errno"
    | .ok () => fail "injected pre-commit failure published readiness"
    expectAbsent directory readyName
      "pre-commit failure exposed the final ready name"
    let some temporary ← temporaryName.get
      | fail "pre-commit failure did not identify its temporary"
    expectAbsent directory temporary
      "pre-commit failure leaked its private temporary"
    discard <| fromSys "close failure runtime directory" (← close directory)

def testSameIdentityRewriteIsRejected : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open rewrite runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := "rewrite.ready"
    let processId : Pid := 53
    let altered := s!"ready {childHostProtocolVersion} {processId}\n" |>.toUTF8
    let temporaryName ← IO.mkRef (none : Option String)
    let hooks : ReadyPublicationHooks := {
      beforePublish := fun temporary => do
        temporaryName.set (some temporary)
        rewritePrivateAt directory temporary altered
    }
    match ← publishReadyWithHooks (root / readyName).toString processId hooks with
    | .error error =>
        expectEq error Errno.permissionDenied
          "same-identity payload rewrite changed rejection errno"
    | .ok () => fail "same-identity payload rewrite published readiness"
    expectAbsent directory readyName
      "same-identity payload rewrite exposed the final ready name"
    let some temporary ← temporaryName.get
      | fail "same-identity payload rewrite did not identify its temporary"
    expectAbsent directory temporary
      "same-identity payload rewrite leaked its temporary"
    discard <| fromSys "close rewrite runtime directory" (← close directory)

def testExactPayloadReplacementIsRejected : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open replacement runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := "replacement.ready"
    let processId : Pid := 54
    let expected := s!"READY {childHostProtocolVersion} {processId}\n" |>.toUTF8
    let temporaryName ← IO.mkRef (none : Option String)
    let hooks : ReadyPublicationHooks := {
      afterTemporaryCreated := fun temporary => do
        temporaryName.set (some temporary)
        match ← unlinkAt directory temporary with
        | .error error => pure (.error error)
        | .ok () => createPrivateAt directory temporary expected
    }
    match ← publishReadyWithHooks (root / readyName).toString processId hooks with
    | .error error =>
        expectEq error Errno.permissionDenied
          "exact-payload replacement changed identity rejection errno"
    | .ok () => fail "exact-payload replacement published readiness"
    expectAbsent directory readyName
      "exact-payload replacement exposed the final ready name"
    let some temporary ← temporaryName.get
      | fail "exact-payload replacement did not identify its temporary"
    expectAbsent directory temporary
      "exact-payload replacement leaked its temporary"
    discard <| fromSys "close replacement runtime directory" (← close directory)

def testHardLinkAliasIsRejected : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open alias runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := "alias.ready"
    let aliasName := "injected.alias"
    let temporaryName ← IO.mkRef (none : Option String)
    let hooks : ReadyPublicationHooks := {
      beforePublish := fun temporary => do
        temporaryName.set (some temporary)
        linkAtNoReplace directory temporary directory aliasName
    }
    match ← publishReadyWithHooks (root / readyName).toString 55 hooks with
    | .error error =>
        expectEq error Errno.permissionDenied
          "hard-link alias changed single-link rejection errno"
    | .ok () => fail "hard-link alias published readiness"
    expectAbsent directory readyName
      "hard-link alias exposed the final ready name"
    let some temporary ← temporaryName.get
      | fail "hard-link alias did not identify its temporary"
    expectAbsent directory temporary
      "hard-link alias rejection leaked the construction name"
    discard <| fromSys "remove injected hard-link alias"
      (← unlinkAt directory aliasName)
    discard <| fromSys "close alias runtime directory" (← close directory)

private def testThrowingHookCleansTemporary (afterCreation : Bool) : IO Unit :=
  withPrivateDirectory fun root => do
    let directory ← fromSys "open throwing-hook runtime directory"
      (← openPrivateDirectory root.toString)
    let readyName := if afterCreation then "throw-create.ready" else "throw-publish.ready"
    let temporaryName ← IO.mkRef (none : Option String)
    let throwHook := fun (temporary : String) => do
      temporaryName.set (some temporary)
      throw (IO.userError "injected ready-publication hook exception")
    let hooks : ReadyPublicationHooks := if afterCreation then
        { afterTemporaryCreated := throwHook }
      else
        { beforePublish := throwHook }
    match ← publishReadyWithHooks (root / readyName).toString 56 hooks with
    | .error error =>
        expectEq error Errno.io "throwing publication hook changed containment errno"
    | .ok () => fail "throwing publication hook escaped its cleanup path"
    expectAbsent directory readyName
      "throwing publication hook exposed the final ready name"
    let some temporary ← temporaryName.get
      | fail "throwing publication hook did not identify its temporary"
    expectAbsent directory temporary
      "throwing publication hook leaked its temporary"
    discard <| fromSys "close throwing-hook runtime directory" (← close directory)

def run : IO Unit := do
  testFinalNameIsAtomicCommitBoundary
  testExistingTamperIsNotReplaced
  testPreCommitFailureCleansTemporary
  testSameIdentityRewriteIsRejected
  testExactPayloadReplacementIsRejected
  testHardLinkAliasIsRejected
  testThrowingHookCleansTemporary true
  testThrowingHookCleansTemporary false
  IO.println "child-host ready-publication tests passed"

end ProcessGuard.Test.ChildHostReady

def main : IO Unit := ProcessGuard.Test.ChildHostReady.run
