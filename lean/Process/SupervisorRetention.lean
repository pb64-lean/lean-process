module

public import Process.RegistryRetention
public import Process.SupervisorSource
import all Process.RegistryRetention
import all ProcessGuard.Posix
import all ProcessGuard.Signals
import all Init.System.Promise
import all Init.System.IO

public section

namespace Process.SupervisorRetention

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

/-- Directory streams retain the exact filesystem descriptor adopted by fdopendir. -/
structure DirectoryView (world : Type) where
  descriptor : world → NativeHandle → Option Fd

/--
Single-operation ownership contracts for the supervisor's ambient work. Closing
a descriptor preserves other leases only. The designated stderr stream is the
supervisor's native output endpoint, not an arbitrary user callback.
-/
structure NativeBoundary (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (kernel : world → KernelState)
    (directories : DirectoryView world) (stderr : IO.FS.Stream) : Prop where
  reference : ∀ {α} {cell : IO.Ref α} {before after result},
    io.execute cell.get before result after → RetainsExcept [] (kernel before) (kernel after)
  task : ∀ {α : Type} {task : Task α} {before after result},
    base.execute (IO.getTaskState task) before result after → RetainsExcept [] (kernel before) (kernel after)
  wait : ∀ {pid options before after result},
    io.execute (Native.waitpidRaw pid options) before result after → RetainsExcept [] (kernel before) (kernel after)
  lstat : ∀ {path before after result},
    io.execute (Native.lstatRaw path) before result after → RetainsExcept [] (kernel before) (kernel after)
  owner : ∀ {before after result},
    io.execute Native.geteuidRaw before result after → RetainsExcept [] (kernel before) (kernel after)
  opened : ∀ {path flags mode before after result},
    io.execute (Native.openRaw path flags mode) before result after → RetainsExcept [] (kernel before) (kernel after)
  fresh : ∀ {path flags mode before after descriptor},
    io.execute (Native.openRaw path flags mode) before (.ok descriptor) after →
      (kernel before).pidfds descriptor = none
  stat : ∀ {descriptor before after result},
    io.execute (Native.fstatRaw descriptor) before result after → RetainsExcept [] (kernel before) (kernel after)
  close : ∀ {descriptor before after result},
    io.execute (Native.closeRaw descriptor) before result after → RetainsExcept [descriptor] (kernel before) (kernel after)
  directory : ∀ {descriptor before after result},
    io.execute (Native.fdopendirRaw descriptor) before result after → RetainsExcept [] (kernel before) (kernel after)
  adopts : ∀ {descriptor before after stream},
    io.execute (Native.fdopendirRaw descriptor) before (.ok stream) after →
      directories.descriptor after stream = some descriptor
  readEntry : ∀ {stream before after result},
    io.execute (Native.readdirRaw stream) before result after →
      RetainsExcept [] (kernel before) (kernel after) ∧
        directories.descriptor after = directories.descriptor before
  closeDirectory : ∀ {stream descriptor before after result},
    directories.descriptor before stream = some descriptor →
    io.execute (Native.closedirRaw stream) before result after →
      RetainsExcept [descriptor] (kernel before) (kernel after)
  clock : ∀ {before after result},
    io.execute IO.monoMsNow before result after → RetainsExcept [] (kernel before) (kernel after)
  poll : ∀ {descriptor events timeout before after result},
    io.execute (Native.pollRaw descriptor events timeout) before result after → RetainsExcept [] (kernel before) (kernel after)
  stderrRead : ∀ {before after result},
    io.execute IO.getStderr before result after →
      result = stderr ∧ RetainsExcept [] (kernel before) (kernel after)
  stderrError : ∀ {before after error},
    errors.fails IO.getStderr before error after → RetainsExcept [] (kernel before) (kernel after)
  write : ∀ {text before after result},
    io.execute (stderr.putStr text) before result after → RetainsExcept [] (kernel before) (kernel after)
  writeError : ∀ {text before after error},
    errors.fails (stderr.putStr text) before error after → RetainsExcept [] (kernel before) (kernel after)

private theorem retained (step : RetainsExcept [] before after) (live : LiveLease before held lease) :
    LiveLease after held lease := step held lease (by simp) live

section

variable {world : Type} (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
  (errors : ExceptionBoundary IO io) (kernel : world → KernelState)
  (directories : DirectoryView world) (stderr : IO.FS.Stream)
  (native : NativeBoundary base io errors kernel directories stderr)

include native

private theorem signal_retains (lifted : BaseLiftBoundary base io)
    (before after : world) (result : UInt32) (held : Fd) (lease : Nat)
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute Posix.caughtSignal before result after) : LiveLease (kernel after) held lease := by
  obtain ⟨readAt, installed, read, continued⟩ := io.bind_inv execution
  have first := retained (native.reference read) live
  cases installed with
  | none => cases (io.pure_inv continued).2; exact first
  | some installed =>
      obtain ⟨resolvedAt, resolved, checked, continued⟩ := io.bind_inv continued
      have checked := lifted.lift_inv checked
      unfold IO.Promise.isResolved IO.hasFinished at checked
      obtain ⟨checkedAt, checkedState, task, checked⟩ := base.bind_inv checked
      cases (base.pure_inv checked).2
      have second := retained (native.task task) first
      split at continued
      all_goals cases (io.pure_inv continued).2; exact second

private theorem wait_retains (pid : Pid) (before after : world) (result : SysResult (Option WaitStatus))
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.waitPidNoHang pid) before result after) : LiveLease (kernel after) held lease := by
  unfold Posix.waitPidNoHang at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · obtain ⟨waitedAt, waited, waiting, continued⟩ := io.bind_inv execution
    have kept := retained (native.wait waiting) live
    cases waited with
    | error error => cases (io.pure_inv continued).2; exact kept
    | ok waited =>
        dsimp only at continued
        split at continued
        · cases (io.pure_inv continued).2; exact kept
        · split at continued
          all_goals cases (io.pure_inv continued).2; exact kept

private theorem lstat_retains (path : String) (before after : world) (result : SysResult StatSnapshot)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.lstat path) before result after) : LiveLease (kernel after) held lease := by
  unfold Posix.lstat at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · obtain ⟨readAt, read, reading, continued⟩ := io.bind_inv execution
    cases read
    all_goals cases (io.pure_inv continued).2; exact retained (native.lstat reading) live

private theorem retire_retains (path : Option String) (before after : world) (result : RetireRequestState)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.inspectRetireRequest path) before result after) : LiveLease (kernel after) held lease := by
  cases path with
  | none => cases (io.pure_inv execution).2; exact live
  | some path =>
      obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv execution
      have first := lstat_retains base io errors kernel directories stderr native path _ _ _ held lease live stating
      cases stated with
      | error error =>
          dsimp only at continued
          split at continued
          all_goals cases (io.pure_inv continued).2; exact first
      | ok stat =>
          obtain ⟨ownerAt, owner, readOwner, continued⟩ := io.bind_inv continued
          have second := retained (native.owner readOwner) first
          split at continued
          all_goals cases (io.pure_inv continued).2; exact second

private theorem open_retains (path : String) (flags : Int32) (mode : UInt32)
    (before after : world) (result : SysResult Fd) (held : Fd) (lease : Nat)
    (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.openPath path flags mode) before result after) : LiveLease (kernel after) held lease := by
  unfold Posix.openPath at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · exact retained (native.opened execution) live

private theorem open_fresh (path : String) (flags : Int32) (mode : UInt32)
    (before after : world) (descriptor : Fd)
    (execution : io.execute (Posix.openPath path flags mode) before (.ok descriptor) after) :
    (kernel before).pidfds descriptor = none := by
  unfold Posix.openPath at execution
  split at execution
  · cases (io.pure_inv execution).1
  · exact native.fresh execution

private theorem stat_retains (descriptor : Fd) (before after : world) (result : SysResult StatSnapshot)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.fstat descriptor) before result after) : LiveLease (kernel after) held lease := by
  obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv execution
  cases stated
  all_goals cases (io.pure_inv continued).2; exact retained (native.stat stating) live

private theorem close_retains (descriptor : Fd) (before after : world) (result : Unit)
    (held : Fd) (lease : Nat) (different : held ≠ descriptor) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.closeIgnoringErrors descriptor) before result after) : LiveLease (kernel after) held lease := by
  obtain ⟨closedAt, closed, closing, continued⟩ := io.bind_inv execution
  cases (io.pure_inv continued).2
  exact native.close closing held lease (by simpa) live

private theorem lease_contents_retains (runtime : Machine.LoopBoundary io)
    (stream : NativeHandle) (descriptor : Fd) (before after : world) (result : OperationLeaseState)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (owned : directories.descriptor before stream = some descriptor)
    (execution : io.execute (Posix.operationLeaseContents stream) before result after) :
    LiveLease (kernel after) held lease ∧ directories.descriptor after stream = some descriptor := by
  obtain ⟨readAt, returned, read, projected⟩ := io.bind_inv execution
  cases (io.pure_inv projected).2
  have leaf : ∀ {α} {operation : LeaseDirectoryEffects.Operation α} {before after result},
      io.execute (LeaseDirectoryEffects.invoke operation) before result after →
        RetainsExcept [] (kernel before) (kernel after) ∧
          directories.descriptor after = directories.descriptor before := by
    intro α operation before after result executed
    cases operation with
    | read stream => exact native.readEntry executed
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun first _ _ last => RetainsExcept [] (kernel first) (kernel last) ∧
      directories.descriptor last = directories.descriptor first)
    (LeaseDirectoryEffects.machine stream) LeaseDirectoryEffects.invoke leaf () before after returned read
  apply observes_preserves
    (fun first (_ : LeaseDirectoryEffects.Operation _) _ last =>
      RetainsExcept [] (kernel first) (kernel last) ∧
        directories.descriptor last = directories.descriptor first)
    (fun state => LiveLease (kernel state) held lease ∧ directories.descriptor state stream = some descriptor)
    ?_ ⟨live, owned⟩ observed
  intro α first last operation result initial step
  exact ⟨retained step.1 initial.1, by rw [step.2]; exact initial.2⟩

theorem leases_retain_existing_pidfd (runtime : Machine.LoopBoundary io)
    (path : String) (before after : world) (result : OperationLeaseState)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.inspectOperationLeases path) before result after) : LiveLease (kernel after) held lease := by
  obtain ⟨openedAt, opened, opening, continued⟩ := io.bind_inv execution
  have first := open_retains base io errors kernel directories stderr native path _ _ _ _ _ held lease live opening
  cases opened with
  | error error => cases (io.pure_inv continued).2; exact first
  | ok descriptor =>
      have fresh := open_fresh base io errors kernel directories stderr native path _ _ _ _ descriptor opening
      have different : held ≠ descriptor := by
        intro same
        rw [← same, live.1] at fresh
        cases fresh
      obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv continued
      have prior := stat_retains base io errors kernel directories stderr native descriptor _ _ _ held lease first stating
      cases stated with
      | error error =>
          obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
          cases (io.pure_inv returned).2
          exact close_retains base io errors kernel directories stderr native descriptor _ _ _ held lease different prior closing
      | ok stat =>
          obtain ⟨ownerAt, owner, reading, continued⟩ := io.bind_inv continued
          have prior := retained (native.owner reading) prior
          split at continued
          · obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
            cases (io.pure_inv returned).2
            exact close_retains base io errors kernel directories stderr native descriptor _ _ _ held lease different prior closing
          · obtain ⟨directoryAt, directory, creating, continued⟩ := io.bind_inv continued
            have prior := retained (native.directory creating) prior
            cases directory with
            | error error =>
                obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
                cases (io.pure_inv returned).2
                exact close_retains base io errors kernel directories stderr native descriptor _ _ _ held lease different prior closing
            | ok stream =>
                have owned := native.adopts creating
                obtain ⟨readAt, read, reading, continued⟩ := io.bind_inv continued
                obtain ⟨prior, owned⟩ := lease_contents_retains base io errors kernel directories stderr native runtime
                  stream descriptor _ _ _ held lease prior owned reading
                obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
                have prior := native.closeDirectory owned closing held lease (by simpa) prior
                cases closed
                all_goals cases (io.pure_inv returned).2; exact prior

private theorem clock_retains (before after : world) (result : SysResult UInt64)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute Posix.monotonicMilliseconds before result after) : LiveLease (kernel after) held lease := by
  obtain ⟨clockAt, clock, reading, continued⟩ := io.bind_inv execution
  have prior := retained (native.clock reading) live
  split at continued
  all_goals cases (io.pure_inv continued).2; exact prior

private theorem poll_retains (descriptor : Fd) (timeout : UInt32) (before after : world) (result : SysResult PollResult)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (Posix.pollOne descriptor timeout) before result after) : LiveLease (kernel after) held lease := by
  unfold Posix.pollOne at execution
  split at execution
  · cases (io.pure_inv execution).2; exact live
  · obtain ⟨polledAt, polled, polling, continued⟩ := io.bind_inv execution
    cases polled
    all_goals cases (io.pure_inv continued).2; exact retained (native.poll polling) live

private theorem diagnostic_retains (message : String) (before after : world) (result : Unit)
    (held : Fd) (lease : Nat) (live : LiveLease (kernel before) held lease)
    (execution : io.execute (tryCatch (IO.eprintln message) (fun _ => pure ())) before result after) :
    LiveLease (kernel after) held lease := by
  rcases errors.catch_inv execution with original | ⟨failedAt, error, failed, handled⟩
  · unfold IO.eprintln IO.eprint at original
    obtain ⟨streamAt, stream, getting, writing⟩ := io.bind_inv original
    obtain ⟨rfl, prior⟩ := native.stderrRead getting
    exact retained (native.write writing) (retained prior live)
  · cases (io.pure_inv handled).2
    unfold IO.eprintln IO.eprint at failed
    rcases errors.bind_inv failed with getting | ⟨streamAt, stream, getting, writing⟩
    · exact retained (native.stderrError getting) live
    · obtain ⟨rfl, prior⟩ := native.stderrRead getting
      exact retained (native.writeError writing) (retained prior live)

theorem ambient_retains_existing_pidfds (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (before after : world) (activity : SupervisorSource.Ambient io before after) :
    RetainsExcept [] (kernel before) (kernel after) := by
  intro held lease allowed live
  induction activity with
  | same => exact live
  | signal ran => exact signal_retains base io errors kernel directories stderr native lifted _ _ _ held lease live ran
  | wait ran => exact wait_retains base io errors kernel directories stderr native _ _ _ _ held lease live ran
  | retire ran => exact retire_retains base io errors kernel directories stderr native _ _ _ _ held lease live ran
  | leases ran => exact leases_retain_existing_pidfd base io errors kernel directories stderr native runtime _ _ _ _ held lease live ran
  | diagnostic ran => exact diagnostic_retains base io errors kernel directories stderr native _ _ _ _ held lease live ran
  | clock ran => exact clock_retains base io errors kernel directories stderr native _ _ _ held lease live ran
  | poll ran => exact poll_retains base io errors kernel directories stderr native _ _ _ _ _ held lease live ran
  | trans first rest ihFirst ihRest => exact ihRest (ihFirst live)

theorem ambient_preserves_inventory_ownership (lifted : BaseLiftBoundary base io)
    (runtime : Machine.LoopBoundary io) (inventory : RegistrationInventory daemonPid)
    (before after : world) (owned : InventoryOwnership inventory (kernel before))
    (activity : SupervisorSource.Ambient io before after) : InventoryOwnership inventory (kernel after) :=
  owned.frame inventory (kernel before) (kernel after)
    (ambient_retains_existing_pidfds base io errors kernel directories stderr native lifted runtime before after activity)

end

end Process.SupervisorRetention
