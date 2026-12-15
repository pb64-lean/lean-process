import ProcessGuard.Posix

/-!
# Linux socket-pair relocation custody regression

Force a diagnostic only after the real relocation close has run, reuse that
exact descriptor number with a sentinel file, and prove configuration cleanup
never retries the consumed number. Both socket endpoints and both representative
late diagnostics are exercised.
-/

namespace ProcessGuard.Test.SocketPairCustody

open ProcessGuard.Posix

private def privateDirectoryRights : IO.FileRight := {
  user := { read := true, write := true, execution := true }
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

private inductive Endpoint where
  | guard
  | child
  deriving Repr, BEq

private def Endpoint.descriptor : Endpoint → SocketPair → Fd
  | .guard, pair => pair.guard
  | .child, pair => pair.child

private def closeSentinels
    (sentinels : IO.Ref (Array (Fd × System.FilePath))) : IO Unit := do
  let current ← sentinels.get
  sentinels.set #[]
  for (descriptor, _) in current do
    discard <| closeLinuxConsumed descriptor

private def expectClosed (descriptor : Fd) (message : String) : IO Unit := do
  match ← descriptorIdentity descriptor with
  | .error _ => pure ()
  | .ok _ => fail message

private def testAtomicCloseOnExec : IO Unit := do
  expect (Constants.sockCloexec != 0) "Linux socketpair lacks SOCK_CLOEXEC"
  let pair ← fromSys "create close-on-exec socketpair" (← socketPair 0 2_000)
  try
    for descriptor in [pair.guard, pair.child] do
      let flags ← fromSys "get socket descriptor flags"
        (← Native.fcntlGetRaw descriptor Constants.fGetFd)
      expect ((flags &&& Constants.fdCloexec) != 0) "socket created without FD_CLOEXEC"
  finally
    discard <| closeLinuxConsumed pair.guard
    discard <| closeLinuxConsumed pair.child

private def testInvalidOwnedPairInputConsumesEndpoints : IO Unit := do
  let seed ← fromSys "invalid-input seed socketpair" (← socketPair 0 2_000)
  match ← configureOwnedSocketPairForTesting seed 0 0 fun _ _ =>
      fail "invalid input invoked the post-close hook" with
  | .ok configured =>
      discard <| closeLinuxConsumed configured.guard
      if configured.child != configured.guard then
        discard <| closeLinuxConsumed configured.child
      fail "owned-pair configuration accepted a zero timeout"
  | .error error =>
      expectEq error Errno.invalidArgument
        "owned-pair configuration changed invalid-input classification"
  expectClosed seed.guard
    "invalid owned-pair input retained the guard endpoint"
  expectClosed seed.child
    "invalid owned-pair input retained the child endpoint"

private def runDiagnosticCase
    (endpoint : Endpoint) (diagnostic : Errno) (label : String) : IO Unit := do
  let root : System.FilePath :=
    s!"/tmp/lpg-sp-{label}-{← getpid}-{← IO.monoNanosNow}"
  IO.FS.createDir root
  IO.setAccessRights root privateDirectoryRights
  let sentinels ← IO.mkRef (#[] : Array (Fd × System.FilePath))
  let exactSentinel ← IO.mkRef (none : Option (Fd × System.FilePath))
  let relocationDuplicate ← IO.mkRef (none : Option Fd)
  let closeCalls ← IO.mkRef 0
  let seed ← fromSys s!"{label} seed socketpair" (← socketPair 0 2_000)
  let reserved := endpoint.descriptor seed
  let peer := match endpoint with
    | .guard => seed.child
    | .child => seed.guard
  try
    expect (seed.guard != seed.child) s!"{label} seed endpoints were not distinct"
    let afterRelocationClose := fun descriptor duplicate => do
      closeCalls.modify (· + 1)
      expectEq descriptor reserved s!"{label} hook observed the wrong descriptor"
      expect (duplicate != descriptor) s!"{label} relocation did not mint a fresh descriptor"
      relocationDuplicate.set (some duplicate)
      let mut found := false
      for index in [0:1_024] do
        unless found do
          let path := root / s!"sentinel-{index}"
          let sentinel ← fromSys s!"{label} open sentinel"
            (← openReadyFile path.toString)
          sentinels.set ((← sentinels.get).push (sentinel, path))
          if sentinel == descriptor then
            exactSentinel.set (some (sentinel, path))
            found := true
      unless found do
        fail s!"{label} could not force exact reuse of consumed fd {descriptor}"
      pure (some diagnostic)
    match ← configureOwnedSocketPairForTesting seed reserved 2_000
        afterRelocationClose with
    | .ok configured =>
        discard <| closeLinuxConsumed configured.guard
        if configured.child != configured.guard then
          discard <| closeLinuxConsumed configured.child
        fail s!"{label} accepted an injected post-close diagnostic"
    | .error error =>
        expectEq error diagnostic s!"{label} changed the injected diagnostic"
    expectEq (← closeCalls.get) 1 s!"{label} relocation close was not observed once"
    expectClosed peer s!"{label} cleanup retained the non-reserved peer"
    let some duplicate ← relocationDuplicate.get
      | fail s!"{label} hook did not record the relocation duplicate"
    expectClosed duplicate s!"{label} cleanup retained the relocation duplicate"
    let some (sentinel, sentinelPath) ← exactSentinel.get
      | fail s!"{label} did not establish exact descriptor reuse"
    let payload := s!"{label}\n"
    match ← writeAll sentinel payload.toUTF8 with
    | .ok () => pure ()
    | .error error =>
        fail s!"{label} cleanup retried the consumed fd: {strerror error}"
    match ← fsync sentinel with
    | .ok () => pure ()
    | .error error => fail s!"{label} could not sync the reused fd: {strerror error}"
    closeSentinels sentinels
    expectEq (← IO.FS.readFile sentinelPath) payload
      s!"{label} exact-reuse sentinel lost its payload"
    IO.FS.removeDirAll root
  catch error =>
    closeSentinels sentinels
    try IO.FS.removeDirAll root catch _ => pure ()
    throw error

def run : IO Unit := do
  setPrivateUmask
  testAtomicCloseOnExec
  testInvalidOwnedPairInputConsumesEndpoints
  runDiagnosticCase .guard Errno.io "guard-eio"
  runDiagnosticCase .guard Errno.interrupted "guard-eintr"
  runDiagnosticCase .child Errno.io "child-eio"
  runDiagnosticCase .child Errno.interrupted "child-eintr"
  IO.println "socket-pair relocation custody tests passed"

end ProcessGuard.Test.SocketPairCustody

def main : IO Unit := ProcessGuard.Test.SocketPairCustody.run
