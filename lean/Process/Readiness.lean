module

public import Process.Managed
import all Process.Managed
import all ProcessGuard.Posix

public section

namespace Process.Readiness

open Process.Effect Process.Managed ProcessGuard.Posix

theorem open_io_provenance (io : MonadSemantics IO world)
    (directory descriptor : Fd) (name : String) (maximum size : UInt64)
    (before after : world)
    (checked : {result : SysResult (Fd × UInt64) //
      ∃ trace, Executes (PrivateInputEffects.program directory name maximum) trace result})
    (execution : io.execute (PrivateInputEffects.openChecked directory name maximum) before checked after)
    (success : checked.val = .ok (descriptor, size)) :
    ∃ openedAt statedAt stat owner,
      io.execute (PrivateInputEffects.invoke (.openAt directory name)) before (.ok descriptor) openedAt ∧
      io.execute (PrivateInputEffects.invoke (.stat descriptor)) openedAt (.ok stat) statedAt ∧
      io.execute (PrivateInputEffects.invoke .owner) statedAt owner after ∧
      PrivateInputEffects.Authenticated stat owner maximum = true ∧ size = stat.sizeBits := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (PrivateInputEffects.invoke operation) before result after)
    (PrivateInputEffects.invoke) (fun ran => ran) (PrivateInputEffects.program directory name maximum)
    before after checked execution
  rw [success] at followed
  obtain ⟨stat, owner, authenticated, sizeEq, traceEq⟩ :=
    PrivateInputEffects.success_authenticated directory descriptor name maximum size trace followed
  rw [traceEq] at observed
  cases observed with
  | cons opened observed =>
    cases observed with
    | cons stated observed =>
      cases observed with
      | cons owned done =>
        cases done
        exact ⟨_, _, stat, owner, opened, stated, owned, authenticated, sizeEq⟩

theorem checked_success_sequence (directory : Fd) (name : String) (pid : UInt32)
    (trace : List (Event ReadyEffects.Operation))
    (execution : Executes (ReadyEffects.program directory name pid) trace (.ok true)) :
    ∃ descriptor size payload opened bytes,
      opened.val = .ok (descriptor, size) ∧ bytes.val = .ok payload ∧
      parseReadyPayload payload pid = .ok () ∧
      trace = [⟨_, .open directory name, opened⟩, ⟨_, .read descriptor, bytes⟩,
        ⟨_, .close descriptor, .ok ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail opened
    rcases opened with ⟨opened, certificate⟩
    cases opened with
    | error error =>
      dsimp only at execution
      split at execution <;> cases execution
    | ok pair =>
      rcases pair with ⟨descriptor, size⟩
      cases execution with
      | call execution =>
        rename_i tail bytes
        rcases bytes with ⟨bytes, reads⟩
        cases execution with
        | call execution =>
          rename_i tail closed
          cases bytes with
          | error error => cases execution
          | ok payload =>
            cases closed with
            | error error => cases execution
            | ok closed =>
              cases closed
              dsimp only at execution
              split at execution
              · cases execution
              · rename_i parsed
                cases execution
                exact ⟨descriptor, size, payload, ⟨.ok (descriptor, size), certificate⟩,
                  ⟨.ok payload, reads⟩, rfl, rfl, parsed, rfl⟩

theorem checked_io_provenance (io : MonadSemantics IO world)
    (directory : Fd) (name : String) (pid : UInt32) (before after : world)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (success : checked.val = .ok true) :
    ∃ openedAt readAt descriptor size payload opened bytes,
      io.execute (PrivateInputEffects.openChecked directory name (UInt64.ofNat maximumReadyBytes)) before opened openedAt ∧
      opened.val = .ok (descriptor, size) ∧
      io.execute (ReadyEffects.readChecked descriptor) openedAt bytes readAt ∧ bytes.val = .ok payload ∧
      io.execute (close descriptor) readAt (.ok ()) after ∧ parseReadyPayload payload pid = .ok () := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (ReadyEffects.invoke operation) before result after)
    (ReadyEffects.invoke) (fun ran => ran) (ReadyEffects.program directory name pid)
    before after checked execution
  rw [success] at followed
  obtain ⟨descriptor, size, payload, opened, bytes, openedEq, bytesEq, parsed, traceEq⟩ :=
    checked_success_sequence directory name pid trace followed
  rw [traceEq] at observed
  cases observed with
  | cons openedRan observed =>
    cases observed with
    | cons readRan observed =>
      cases observed with
      | cons closeRan done =>
        cases done
        exact ⟨_, _, descriptor, size, payload, opened, bytes, openedRan, openedEq, readRan, bytesEq, closeRan, parsed⟩

theorem checked_negative_io_provenance (io : MonadSemantics IO world)
    (directory : Fd) (name : String) (pid : UInt32) (before after : world)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (negative : checked.val = .ok false) :
    ∃ opened : {result : SysResult (Fd × UInt64) // ∃ trace,
      Executes (PrivateInputEffects.program directory name (UInt64.ofNat maximumReadyBytes)) trace result},
      io.execute (PrivateInputEffects.openChecked directory name (UInt64.ofNat maximumReadyBytes)) before opened after ∧
        opened.val = .error Errno.notFound := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (ReadyEffects.invoke operation) before result after)
    ReadyEffects.invoke (fun ran => ran) (ReadyEffects.program directory name pid) before after checked execution
  rw [negative] at followed
  cases followed with
  | call followed =>
    rename_i tail opened
    rcases opened with ⟨opened, certificate⟩
    cases opened with
    | error error =>
      dsimp only at followed
      split at followed
      · rename_i missing
        cases followed
        cases observed with
        | cons opened rest =>
          cases rest
          have same : error = Errno.notFound := by simpa using missing
          exact ⟨_, opened, same ▸ rfl⟩
      · cases followed
    | ok pair =>
      rcases pair with ⟨descriptor, size⟩
      cases followed with
      | call followed =>
        rename_i tail bytes
        rcases bytes with ⟨bytes, reads⟩
        cases followed with
        | call followed =>
          rename_i tail closed
          cases bytes with
          | error error => cases followed
          | ok payload =>
            cases closed with
            | error error => cases followed
            | ok value =>
              cases value
              dsimp only at followed
              split at followed <;> cases followed

structure FileView (world : Type) where
  descriptor : world → Fd → Option Nat
  identity : Nat → FileIdentity
  entry : world → Nat → String → Option FileIdentity
  metadata : world → Nat → StatSnapshot
  effectiveOwner : world → UInt32
  consumed : world → Nat → ByteArray
  retired : world → Nat → Bool

/-- Native observations while the opened descriptor is exclusively retained. -/
structure NativeBoundary (io : MonadSemantics IO world) (view : FileView world) : Prop where
  opened : ∀ directory name before after descriptor directoryLease,
    io.execute (PrivateInputEffects.invoke (.openAt directory name)) before (.ok descriptor) after →
    view.descriptor before directory = some directoryLease →
    ∃ lease, view.entry before directoryLease name = some (view.identity lease) ∧
      view.descriptor after descriptor = some lease ∧ view.consumed after lease = ByteArray.empty
  stat : ∀ descriptor before after stat lease,
    io.execute (PrivateInputEffects.invoke (.stat descriptor)) before (.ok stat) after →
    view.descriptor before descriptor = some lease →
    stat = view.metadata before lease ∧ stat.identity = view.identity lease ∧
      view.descriptor after descriptor = some lease ∧ view.consumed after lease = view.consumed before lease
  owner : ∀ before after owner descriptor lease,
    io.execute (PrivateInputEffects.invoke .owner) before owner after →
    view.descriptor before descriptor = some lease →
    owner = view.effectiveOwner before ∧ view.descriptor after descriptor = some lease ∧
      view.consumed after lease = view.consumed before lease
  read : ∀ descriptor maximum before after bytes lease,
    io.execute (ProcessGuard.Posix.read descriptor maximum) before (.ok bytes) after →
    view.descriptor before descriptor = some lease →
    view.descriptor after descriptor = some lease ∧
      view.consumed after lease = view.consumed before lease ++ bytes
  interrupted : ∀ descriptor maximum before after lease,
    io.execute (ProcessGuard.Posix.read descriptor maximum) before (.error Errno.interrupted) after →
    view.descriptor before descriptor = some lease →
    view.descriptor after descriptor = some lease ∧
      view.consumed after lease = view.consumed before lease
  close : ∀ descriptor before after lease,
    io.execute (close descriptor) before (.ok ()) after →
    view.descriptor before descriptor = some lease →
    view.retired after lease = true ∧ view.consumed after lease = view.consumed before lease

theorem reads_account_bytes (io : MonadSemantics IO world) (view : FileView world)
    (native : NativeBoundary io view) (descriptor : Fd) (lease : Nat)
    (before after : world) (accumulator payload : ByteArray) (trace : List (Event ReadyEffects.ReadOperation))
    (reads : ReadyEffects.Reads descriptor accumulator trace payload)
    (observed : Observes (fun before operation result after =>
      io.execute (ReadyEffects.invokeRead operation) before result after) before trace after)
    (owned : view.descriptor before descriptor = some lease)
    (consumed : view.consumed before lease = accumulator) :
    view.descriptor after descriptor = some lease ∧ view.consumed after lease = payload := by
  induction reads generalizing before after with
  | eof bounded empty =>
    cases observed with
    | cons read done =>
      cases done
      obtain ⟨held, appended⟩ := native.read _ _ _ _ _ lease read owned
      refine ⟨held, ?_⟩
      rw [appended, consumed]
      have emptyBytes : ‹ByteArray› = ByteArray.empty := by
        apply ByteArray.ext
        apply Array.ext
        · simpa [ByteArray.isEmpty] using empty
        · intro i left right
          simp at right
      simp [emptyBytes]
  | interrupted bounded remaining ih =>
    cases observed with
    | cons read observed =>
      obtain ⟨held, unchanged⟩ := native.interrupted _ _ _ _ lease read owned
      exact ih _ _ observed held (unchanged.trans consumed)
  | chunk bounded nonempty remaining ih =>
    cases observed with
    | cons read observed =>
      obtain ⟨held, appended⟩ := native.read _ _ _ _ _ lease read owned
      exact ih _ _ observed held (appended.trans (congrArg (· ++ _) consumed))

theorem read_io_accounts_bytes (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (view : FileView world) (native : NativeBoundary io view) (descriptor : Fd) (lease : Nat)
    (before after : world) (payload : ByteArray)
    (checked : {result : Except Error ByteArray // ∃ trace,
      (ReadyEffects.readMachine descriptor).Executes ByteArray.empty trace result})
    (execution : io.execute (ReadyEffects.readChecked descriptor) before checked after)
    (success : checked.val = .ok payload)
    (owned : view.descriptor before descriptor = some lease)
    (empty : view.consumed before lease = ByteArray.empty) :
    view.descriptor after descriptor = some lease ∧ view.consumed after lease = payload := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun before operation result after => io.execute (ReadyEffects.invokeRead operation) before result after)
    (ReadyEffects.readMachine descriptor) (ReadyEffects.invokeRead) (fun ran => ran)
    ByteArray.empty before after checked execution
  rw [success] at followed
  exact reads_account_bytes io view native descriptor lease before after ByteArray.empty payload trace
    (ReadyEffects.read_success_provenance descriptor ByteArray.empty payload trace followed) observed owned empty

theorem checked_authenticates_native_file (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (view : FileView world) (native : NativeBoundary io view)
    (directory : Fd) (directoryLease : Nat) (name : String) (pid : UInt32) (before after : world)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (success : checked.val = .ok true) (directoryOwned : view.descriptor before directory = some directoryLease) :
    ∃ lease statAt ownerAt payload,
      view.entry before directoryLease name = some (view.identity lease) ∧
      (view.metadata statAt lease).identity = view.identity lease ∧
      PrivateInputEffects.Authenticated (view.metadata statAt lease) (view.effectiveOwner ownerAt)
        (UInt64.ofNat maximumReadyBytes) = true ∧
      view.consumed after lease = payload ∧ parseReadyPayload payload pid = .ok () ∧ view.retired after lease = true := by
  obtain ⟨openedAt, readAt, descriptor, size, payload, opened, bytes, openedRan, openedEq, readRan, bytesEq, closeRan, parsed⟩ :=
    checked_io_provenance io directory name pid before after checked execution success
  obtain ⟨statAt, ownerAt, stat, owner, nativeOpen, nativeStat, nativeOwner, authenticated, sizeEq⟩ :=
    open_io_provenance io directory descriptor name (UInt64.ofNat maximumReadyBytes) size before openedAt opened openedRan openedEq
  obtain ⟨lease, named, owned, empty⟩ := native.opened directory name before statAt descriptor directoryLease nativeOpen directoryOwned
  obtain ⟨sampled, identity, held, statBytes⟩ := native.stat descriptor statAt ownerAt stat lease nativeStat owned
  obtain ⟨uid, held, ownerBytes⟩ := native.owner ownerAt openedAt owner descriptor lease nativeOwner held
  obtain ⟨held, consumed⟩ := read_io_accounts_bytes io runtime view native descriptor lease openedAt readAt payload bytes readRan bytesEq
    held (ownerBytes.trans (statBytes.trans empty))
  obtain ⟨retired, unchanged⟩ := native.close descriptor readAt after lease closeRan held
  exact ⟨lease, statAt, ownerAt, payload, named, sampled ▸ identity, sampled ▸ uid ▸ authenticated,
    unchanged.trans consumed, parsed, retired⟩

end Process.Readiness
