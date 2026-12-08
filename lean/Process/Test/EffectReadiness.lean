import Process.Managed

namespace Process.Test.EffectReadiness

open ProcessGuard.Posix Process.Managed Process.Effect

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def fromSys (result : SysResult α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (strerror error))

private def createReady (directory : Fd) (name : String) (pid : UInt32) : IO Unit := do
  let descriptor ← fromSys (← openPrivateOutputAt directory name)
  try
    discard <| fromSys (← fchmod600 descriptor)
    discard <| fromSys (← writeAll descriptor s!"READY 1 {pid}\n".toUTF8)
  finally
    discard <| fromSys (← close descriptor)

private def withDirectory (test : Fd → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun root => do
    setPrivateUmask
    IO.setAccessRights root { user := { read := true, write := true, execution := true } }
    let directory ← fromSys (← openPrivateDirectory root.toString)
    try test directory finally discard <| fromSys (← close directory)

/-- Replace the pathname after open: the authenticated descriptor still supplies the bytes. -/
private def pathReplacement : IO Unit := withDirectory fun directory => do
  createReady directory "ready" 4321
  let invoke : {α : Type} → ReadyEffects.Operation α → IO α := fun operation =>
    match operation with
    | .open dir name => do
        let result ← ReadyEffects.invoke (.open dir name)
        match result.val with
        | .error _ => pure result
        | .ok _ =>
            discard <| fromSys (← renameAt dir name dir "opened-ready")
            createReady dir name 9876
            pure result
    | .read descriptor => ReadyEffects.invoke (.read descriptor)
    | .close descriptor => ReadyEffects.invoke (.close descriptor)
  let result ← (ReadyEffects.program directory "ready" 4321).interpret invoke
  match result.val with
  | .ok true => pure ()
  | other => throw (IO.userError s!"descriptor-pinned readiness failed: {repr other}")
  let replacement ← ReadyEffects.checked directory "ready" 4321
  match replacement.val with
  | .error (.readyPidMismatch expected actual) =>
      require (expected == 4321 && actual == 9876) "replacement identity was misclassified"
  | other => throw (IO.userError s!"replacement bytes were not independently checked: {repr other}")

/-- A mode change between openat and fstat is rejected and consumes exactly one close. -/
private def descriptorModeChange : IO Unit := withDirectory fun directory => do
  createReady directory "ready" 4321
  let closes ← IO.mkRef (0 : Nat)
  let invoke : {α : Type} → PrivateInputEffects.Operation α → IO α := fun operation =>
    match operation with
    | .openAt dir name => do
        let result ← PrivateInputEffects.invoke (.openAt dir name)
        match result with
        | .error _ => pure result
        | .ok descriptor =>
            discard <| fromSys (← Native.fchmodRaw descriptor 0o644)
            pure result
    | .close descriptor => do
        closes.modify (· + 1)
        PrivateInputEffects.invoke (.close descriptor)
    | .stat descriptor => PrivateInputEffects.invoke (.stat descriptor)
    | .owner => PrivateInputEffects.invoke .owner
  let result ← (PrivateInputEffects.program directory "ready" 128).interpret invoke
  match result.val with
  | .error error => require (error == Errno.permissionDenied) "mode rejection changed errno"
  | .ok (descriptor, _) =>
      discard <| close descriptor
      throw (IO.userError "fstat accepted a non-private opened descriptor")
  require ((← closes.get) == 1) "authentication rejection did not close exactly once"

/-- Exercise the certified loop with real short reads and the final native EOF. -/
private def shortReads : IO Unit := withDirectory fun directory => do
  createReady directory "ready" 4321
  let (descriptor, _) ← fromSys (← openPrivateInputAt directory "ready" 128)
  let calls ← IO.mkRef (0 : Nat)
  try
    let invoke : {α : Type} → ReadyEffects.ReadOperation α → IO α := fun operation =>
      match operation with
      | .read fd maximum => do
          calls.modify (· + 1)
          read fd (min maximum 1)
    let result ← (ReadyEffects.readMachine descriptor).interpret invoke ByteArray.empty
    match result.val with
    | .error error => throw (IO.userError s!"short read failed: {repr error}")
    | .ok payload =>
        require (payload == "READY 1 4321\n".toUTF8) "read machine changed chunk order"
        require ((← calls.get) == payload.size + 1) "read machine returned before EOF"
  finally discard <| fromSys (← close descriptor)

/-- Short native writes and an injected EINTR preserve the original byte slices. -/
private def shortWrites : IO Unit := withDirectory fun directory => do
  let descriptor ← fromSys (← openPrivateOutputAt directory "short-write")
  let payload := "READY 1 4321\n".toUTF8
  let calls ← IO.mkRef (0 : Nat)
  let offsetSeen ← IO.mkRef (0 : Nat)
  try
    let invoke : {α : Type} → WriteEffects.Operation α → IO α := fun operation =>
      match operation with
      | .write fd bytes offset count => do
          require (fd == descriptor && bytes == payload) "write changed its retained descriptor or payload"
          require (offset == (← offsetSeen.get) && count == bytes.size - offset)
            "write skipped or repeated a byte range"
          let call ← calls.get
          calls.set (call + 1)
          if call == 1 then pure (.error Errno.interrupted)
          else
            let result ← Native.writeRaw fd bytes (USize.ofNat offset) (USize.ofNat (min count 3))
            match result with
            | .ok written => offsetSeen.modify (· + written.toNat)
            | .error _ => pure ()
            pure result
    discard <| fromSys (← (WriteEffects.machine descriptor payload).interpret invoke 0).val
    require ((← calls.get) == 6 && (← offsetSeen.get) == payload.size)
      "write loop did not complete all short writes and retry exactly one EINTR"
  finally discard <| fromSys (← close descriptor)
  let (reader, _) ← fromSys (← openPrivateInputAt directory "short-write" 128)
  try
    let actual ← fromSys (← read reader 128)
    require (actual == payload) "native short-write output differs from the original byte payload"
  finally discard <| fromSys (← close reader)

end Process.Test.EffectReadiness

def main : IO Unit := do
  Process.Test.EffectReadiness.pathReplacement
  Process.Test.EffectReadiness.descriptorModeChange
  Process.Test.EffectReadiness.shortReads
  Process.Test.EffectReadiness.shortWrites
