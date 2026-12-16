module

public import ProcessGuard.Constants
public import ProcessGuard.Posix

public section

/-!
# Bootstrap materialization and generation-resource release

The launcher's bootstrap descriptor is anonymous and owner-private.  This
module creates its one pathname only after the supervisor has bound the
credential-directory inode and acquired the generation lifetime lock.

Cleanup is deliberately best effort.  In particular, no diagnostic or
cleanup failure may prevent the lifetime lock from being released, and the
lock is always released after credentials have been cleared and the bound
directory descriptor has been closed.
-/

namespace ProcessGuard

private def bestEffortError (message : String) : IO Unit := do
  try
    IO.eprintln message
  catch _ =>
    pure ()

private def displayCredentialName (name : ByteArray) : String :=
  match String.fromUTF8? name with
  | some text => text
  | none => reprStr name.data

private partial def copyObservedBootstrap
    (source output : Posix.Fd) (remaining : UInt64) : IO (Posix.SysResult Unit) := do
  if remaining == 0 then
    pure (.ok ())
  else
    let requested := UInt32.ofNat (min remaining.toNat controlBufferSize)
    match ← Posix.read source requested with
    | .error error =>
        if error == Posix.Errno.interrupted then
          copyObservedBootstrap source output remaining
        else
          pure (.error error)
    | .ok bytes =>
        if bytes.isEmpty then
          pure (.error Posix.Errno.io)
        else
          match ← Posix.writeAll output bytes with
          | .error error => pure (.error error)
          | .ok () =>
              copyObservedBootstrap source output
                (remaining - UInt64.ofNat bytes.size)

private partial def requireBootstrapEof (source : Posix.Fd) :
    IO (Posix.SysResult Unit) := do
  match ← Posix.read source 1 with
  | .error error =>
      if error == Posix.Errno.interrupted then
        requireBootstrapEof source
      else
        pure (.error error)
  | .ok bytes =>
      if bytes.isEmpty then
        pure (.ok ())
      else
        pure (.error Posix.Errno.fileTooLarge)

private def populateBootstrap
    (source output : Posix.Fd) (observedSize : UInt64) :
    IO (Posix.SysResult Unit) := do
  match ← copyObservedBootstrap source output observedSize with
  | .error error => pure (.error error)
  | .ok () =>
      match ← requireBootstrapEof source with
      | .error error => pure (.error error)
      | .ok () =>
          match ← Posix.fchmod600 output with
          | .error error => pure (.error error)
          | .ok () => Posix.fsync output

/--
Close a newly-created bootstrap output, preserving an earlier error.  Any
failed materialization removes the descriptor-relative pathname; close and
unlink failures cannot replace the operation's primary errno.
-/
private def finishBootstrapOutput
    (directory output : Posix.Fd) (name : String) (result : Posix.SysResult Unit) :
    IO (Posix.SysResult Unit) := do
  let closeResult ← Posix.close output
  let completed : Posix.SysResult Unit :=
    match result with
    | .error error => .error error
    | .ok () => closeResult
  match completed with
  | .ok () => pure (.ok ())
  | .error error =>
      discard <| Posix.unlinkAt directory name
      pure (.error error)

/--
Validate and rewind the anonymous bootstrap source, exclusively materialize
an opaque bootstrap file relative to the already-bound credential directory,
copy exactly the size observed by validation, reject concurrent growth, and
durably close the result.
-/
def materializeBootstrap
    (source credentialDirectory : Posix.Fd)
    (name : String := defaultBootstrapFileName) : IO (Posix.SysResult Unit) := do
  if !validBootstrapFileName name then return .error Posix.Errno.invalidArgument
  match ← Posix.validateBootstrapSource source (UInt64.ofNat maxBootstrapBytes) with
  | .error error => pure (.error error)
  | .ok observedSize =>
      match ← Posix.seekStart source with
      | .error error => pure (.error error)
      | .ok () =>
          match ← Posix.openBootstrapOutput credentialDirectory name with
          | .error error => pure (.error error)
          | .ok output =>
              let result ← populateBootstrap source output observedSize
              finishBootstrapOutput credentialDirectory output name result

private def removeCredential
    (directory : Posix.Fd) (name : ByteArray) (lock : Option Posix.FileIdentity) :
    IO (Posix.SysResult Unit) := do
  if let some protectedIdentity := lock then
    match ← Posix.statEntryAtBytesNoFollow directory name with
    | .error error => return .error error
    | .ok stat => if stat.identity == protectedIdentity then return .ok ()
  Posix.unlinkAtBytes directory name

/--
Inspect at most the first 4096 flat entries from the bound credential-directory
inode. Preserve the held lock even if it has acquired a name in this directory.
`unlinkat` removes a symlink itself and cannot follow its target.
Diagnostics are bounded and best effort so teardown remains bounded too.
-/
def clearRuntimeCredentials
    (credentialDirectory : Posix.Fd) (lifetimeLock : Option Posix.Fd) : IO Unit := do
  let mut lock := none
  if let some descriptor := lifetimeLock then
    match ← Posix.descriptorIdentity descriptor with
    | .ok identity => lock := some identity
    | .error error =>
        bestEffortError
          s!"process-guard: could not identify lifetime lock during cleanup: {Posix.strerror error}"
        return
  match ← Posix.listDirectoryNames credentialDirectory
      (UInt32.ofNat maxCredentialCleanupEntries) with
  | .error error =>
      bestEffortError
        s!"process-guard: could not inspect runtime credentials: {Posix.strerror error}"
  | .ok listing =>
      let boundedNames := listing.names.take maxCredentialCleanupEntries
      let mut cleanupErrors := 0
      let mut removalErrorsLogged := 0
      for name in boundedNames do
        match ← removeCredential credentialDirectory name lock with
        | .ok () => pure ()
        | .error error =>
            unless error == Posix.Errno.notFound do
              if removalErrorsLogged < maxCredentialCleanupErrorLogs then
                bestEffortError
                  s!"process-guard: could not remove runtime credential {displayCredentialName name}: {Posix.strerror error}"
                removalErrorsLogged := removalErrorsLogged + 1
              cleanupErrors := cleanupErrors + 1
      -- A late `readdir`/`closedir` error must not erase the names already
      -- obtained from the bound directory. Remove those first; only then
      -- report that the remainder of the scan was unavailable.
      match listing.error with
      | none => pure ()
      | some error =>
          cleanupErrors := cleanupErrors + 1
          bestEffortError
            s!"process-guard: could not finish inspecting runtime credentials: {Posix.strerror error}"
      if listing.names.size > maxCredentialCleanupEntries then
        cleanupErrors := cleanupErrors + 1
        bestEffortError
          s!"process-guard: runtime credential cleanup exceeded the {maxCredentialCleanupEntries}-entry bound"
      if cleanupErrors > maxCredentialCleanupErrorLogs then
        bestEffortError
          s!"process-guard: runtime credential cleanup had {cleanupErrors} errors (only the first {maxCredentialCleanupErrorLogs} removal errors were logged)"

private def bestEffortClose (descriptor : Posix.Fd) (failure : Posix.Errno → String) :
    IO Unit := do
  match ← Posix.close descriptor with
  | .ok () => pure ()
  | .error error => bestEffortError (failure error)

/--
Release generation resources in the security-critical order: clear runtime
credentials, close the bound directory, then release the optional lifetime
lock. Every operation, including diagnostic output, is best effort.
-/
def releaseGenerationResources
    (credentialDirectory : Posix.Fd) (lifetimeLock : Option Posix.Fd) : IO Unit := do
  clearRuntimeCredentials credentialDirectory lifetimeLock
  bestEffortClose credentialDirectory fun error =>
    s!"process-guard: could not close private credential directory: {Posix.strerror error}"
  match lifetimeLock with
  | none => pure ()
  | some descriptor =>
      bestEffortClose descriptor fun error =>
        s!"process-guard: could not release lifetime lock: {Posix.strerror error}"

end ProcessGuard
