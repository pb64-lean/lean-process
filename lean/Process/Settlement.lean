module

public import Process.Ownership
public import Process.Managed
public import Process.Memory
import all Process.Managed

public section

/-!
Primitive caller-side resource meanings. Identities name retained kernel objects,
not reusable descriptor numbers. The observation relations are explicit native
boundary hypotheses, not axioms or assumptions that a cleanup function succeeds.
-/

namespace Process.Settlement

open ProcessGuard.Posix Process.Effect Process.Managed

structure ResourceNames where
  child : {config : IO.Process.StdioConfig} → IO.Process.Child config → Nat
  stdin : IO.Process.Child PipedConfig → Nat
  handle : IO.FS.Handle → Nat

structure ResourceState where
  kernel : Ownership.KernelState
  descriptors : Fd → Option Nat
  retired : Nat → Bool
  synced : Nat → Bool
  eof : Nat → Bool
  missing : Nat → String → Bool
  /-- Identifies an execution cut independently of its physical resource projection. -/
  observation : Nat := 0

/--
Owned descriptors cannot be replaced by ambient operations. Retirement, EOF,
and synchronized output are facts about object lifetimes. Missing private ready
names are stable only after their configured writers have been quiesced.
-/
structure ResourceAdvance (owned : List Fd) (before after : ResourceState) : Prop where
  kernel : Ownership.KernelAdvance [] before.kernel after.kernel
  descriptors : ∀ descriptor, descriptor ∈ owned →
    after.descriptors descriptor = before.descriptors descriptor
  active : ∀ descriptor lease, descriptor ∈ owned → before.descriptors descriptor = some lease →
    before.retired lease = false → after.retired lease = false
  retired : ∀ lease, before.retired lease = true → after.retired lease = true
  synced : ∀ lease, before.synced lease = true → after.synced lease = true
  eof : ∀ lease, before.eof lease = true → after.eof lease = true
  missing : ∀ directory name, before.missing directory name = true → after.missing directory name = true

theorem ResourceAdvance.refl (owned : List Fd) (state : ResourceState) : ResourceAdvance owned state state :=
  ⟨Ownership.KernelAdvance.refl [] state.kernel, by intros; rfl, by intros; assumption,
    by intros; assumption, by intros; assumption, by intros; assumption, by intros; assumption⟩

theorem ResourceAdvance.trans (owned : List Fd) (first middle last : ResourceState)
    (left : ResourceAdvance owned first middle) (right : ResourceAdvance owned middle last) :
    ResourceAdvance owned first last := by
  constructor
  · exact Ownership.KernelAdvance.trans [] first.kernel middle.kernel last.kernel left.kernel right.kernel
  · intro descriptor held
    exact (right.descriptors descriptor held).trans (left.descriptors descriptor held)
  · intro descriptor lease held bound active
    exact right.active descriptor lease held ((left.descriptors descriptor held).trans bound)
      (left.active descriptor lease held bound active)
  · intro lease retired
    exact right.retired lease (left.retired lease retired)
  · intro lease synced
    exact right.synced lease (left.synced lease synced)
  · intro lease eof
    exact right.eof lease (left.eof lease eof)
  · intro directory name missing
    exact right.missing directory name (left.missing directory name missing)

theorem ResourceAdvance.forget (owned : List Fd) (before after : ResourceState)
    (frame : ResourceAdvance owned before after) : ResourceAdvance [] before after :=
  ⟨frame.kernel, by simp, by simp, frame.retired, frame.synced, frame.eof, frame.missing⟩

theorem ResourceAdvance.restrict (owned retained : List Fd) (before after : ResourceState)
    (included : ∀ descriptor, descriptor ∈ retained → descriptor ∈ owned)
    (frame : ResourceAdvance owned before after) : ResourceAdvance retained before after :=
  ⟨frame.kernel, fun descriptor member => frame.descriptors descriptor (included descriptor member),
    fun descriptor lease member => frame.active descriptor lease (included descriptor member),
    frame.retired, frame.synced, frame.eof, frame.missing⟩

structure CellFrames (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) : Prop where
  enter : ∀ mutex before after, memory.enter mutex before after → ResourceAdvance [] before after
  leave : ∀ mutex before after, memory.leave mutex before after → ResourceAdvance [] before after

theorem cell_set_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (frames : CellFrames io memory)
    (mutex : Std.Mutex cell) (value : cell) (before after : ResourceState)
    (execution : io.execute (mutex.atomically (set value)) before () after) : ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  have same := congrArg Prod.fst (memory.set_inv ran)
  dsimp only at same
  subst last
  exact ResourceAdvance.trans [] _ _ _ (frames.enter mutex before first entered) (frames.leave mutex first after left)

theorem cell_get_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (frames : CellFrames io memory)
    (mutex : Std.Mutex cell) (before after : ResourceState) (value : cell)
    (execution : io.execute (mutex.atomically get) before value after) : ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  have same := congrArg Prod.fst (memory.get_inv ran).2
  dsimp only at same
  subst last
  exact ResourceAdvance.trans [] _ _ _ (frames.enter mutex before first entered) (frames.leave mutex first after left)

theorem cell_try_get_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (frames : CellFrames io memory)
    (mutex : Std.Mutex cell) (before after : ResourceState) (value : Option cell)
    (execution : io.execute (mutex.tryAtomically get) before value after) : ResourceAdvance [] before after := by
  cases value with
  | none => exact memory.try_none_inv execution ▸ ResourceAdvance.refl [] before
  | some value =>
    obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.try_lock_inv execution
    have same := congrArg Prod.fst (memory.get_inv ran).2
    dsimp only at same
    subst last
    exact ResourceAdvance.trans [] _ _ _ (frames.enter mutex before first entered) (frames.leave mutex first after left)

theorem advance_state_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Model.Managed.State ResourceState io) (frames : CellFrames io memory)
    (mutex : Std.Mutex Model.Managed.State) (command : Model.Managed.Command)
    (before after : ResourceState) (result : Except Error Unit)
    (execution : io.execute (StateEffects.advance mutex command) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv ran
  obtain ⟨_, unchanged⟩ := memory.get_inv read
  cases unchanged
  have worldSame : last = first := by
    dsimp only at continued
    split at continued
    · obtain ⟨storedAt, stored, written, returned⟩ := memory.atomic.bind_inv continued
      cases stored
      have storedState := memory.set_inv written
      obtain ⟨_, returnedState⟩ := memory.atomic.pure_inv returned
      exact congrArg Prod.fst (returnedState.trans storedState)
    · exact congrArg Prod.fst (memory.atomic.pure_inv continued).2
  subst last
  exact ResourceAdvance.trans [] _ _ _ (frames.enter mutex before first entered) (frames.leave mutex first after left)

def UnlinkNativeStep (ownedDirectory : Fd) :
    {α : Type} → ResourceState → UnlinkEffects.Operation α → α → ResourceState → Prop
  | _, before, .unlink directory name, result, after => ResourceAdvance [ownedDirectory] before after ∧
      ((result = .ok () ∨ result = .error Errno.notFound) →
        ∃ lease, before.descriptors directory = some lease ∧ after.missing lease name = true)

theorem unlink_refines_absence (directory : Fd) (lease : Nat) (name action : String)
    (before after : ResourceState) (trace : List (Event UnlinkEffects.Operation))
    (owned : before.descriptors directory = some lease)
    (execution : (UnlinkEffects.machine directory name action).Executes () trace (.ok ()))
    (observed : Observes (UnlinkNativeStep directory) before trace after) :
    after.descriptors directory = some lease ∧ after.missing lease name = true := by
  obtain ⟨preceding, result, absent, exactTrace⟩ :=
    UnlinkEffects.success_observes_absence directory name action trace execution
  rw [exactTrace] at observed
  obtain ⟨middle, prefixObserved, lastObserved⟩ := observed.split
  have retained : middle.descriptors directory = some lease := by
    apply observes_preserves (UnlinkNativeStep directory)
      (fun state => state.descriptors directory = some lease)
      (initial := owned) (observations := prefixObserved)
    intro α first last operation result previous observation
    cases operation with
    | unlink actual name => exact (observation.1.descriptors _ (by simp)).trans previous
  cases lastObserved with
  | cons unlinked rest =>
      cases rest
      obtain ⟨advance, unlinked⟩ := unlinked
      obtain ⟨actual, binding, gone⟩ := unlinked absent
      rw [retained] at binding
      cases Option.some.inj binding
      exact ⟨(advance.descriptors _ (by simp)).trans retained, gone⟩

structure UnlinkBoundary (semantics : MonadSemantics IO ResourceState) (directory : Fd) : Prop where
  native : ∀ {α} {operation : UnlinkEffects.Operation α} {before after result},
    semantics.execute (UnlinkEffects.invoke operation) before result after →
      UnlinkNativeStep directory before operation result after

theorem unlink_io_refines_absence (semantics : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary semantics) (directory : Fd)
    (boundary : UnlinkBoundary semantics directory) (lease : Nat) (name action : String)
    (before after : ResourceState) (owned : before.descriptors directory = some lease)
    (execution : semantics.execute (UnlinkEffects.checked directory name action) before (.ok ()) after) :
    after.descriptors directory = some lease ∧ after.missing lease name = true := by
  obtain ⟨middle, checked, unlinked, returned⟩ := semantics.bind_inv execution
  obtain ⟨value, state⟩ := semantics.pure_inv returned
  cases state
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
    (UnlinkNativeStep directory) (UnlinkEffects.machine directory name action) UnlinkEffects.invoke
    boundary.native () before _ checked unlinked
  rw [← value] at followed
  exact unlink_refines_absence directory lease name action before _ trace owned followed observed

theorem unlink_observations_frame (directory : Fd) (before after : ResourceState)
    (trace : List (Event UnlinkEffects.Operation))
    (observed : Observes (UnlinkNativeStep directory) before trace after) :
    ResourceAdvance [directory] before after := by
  induction observed with
  | nil => exact ResourceAdvance.refl _ _
  | cons step rest ih =>
    rename_i first β operation result middle remaining last
    cases operation with
    | unlink actual name => exact ResourceAdvance.trans _ _ _ _ step.1 ih

theorem unlink_io_success_frame (semantics : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary semantics) (directory : Fd)
    (native : UnlinkBoundary semantics directory) (name action : String)
    (before after : ResourceState)
    (execution : semantics.execute (UnlinkEffects.checked directory name action) before (.ok ()) after) :
    ResourceAdvance [directory] before after ∧
      ∃ lease, before.descriptors directory = some lease ∧ after.missing lease name = true := by
  obtain ⟨middle, checked, ran, returned⟩ := semantics.bind_inv execution
  obtain ⟨value, state⟩ := semantics.pure_inv returned
  cases state
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
    (UnlinkNativeStep directory) (UnlinkEffects.machine directory name action) UnlinkEffects.invoke
    native.native () before after checked ran
  rw [← value] at followed
  have frame := unlink_observations_frame directory before after trace observed
  obtain ⟨preceding, result, absent, same⟩ := UnlinkEffects.success_observes_absence directory name action trace followed
  have splitObserved := observed
  rw [same] at splitObserved
  obtain ⟨lastBefore, prefixObserved, finalObserved⟩ := splitObserved.split
  have prefixFrame := unlink_observations_frame directory before lastBefore preceding prefixObserved
  cases finalObserved with
  | cons removed done =>
    cases done
    obtain ⟨lease, owned, missing⟩ := removed.2 absent
    have firstOwned := (prefixFrame.descriptors directory (by simp)).symm.trans owned
    exact ⟨frame, lease, firstOwned, missing⟩

/--
`Child.wait` and positive `tryWait` reap the exact exclusively owned child.
Exclusive custody excludes external waiters and automatic SIGCHLD reaping;
negative returns and a zero-result poll do not consume the child identity.
-/
def RootNativeStep (names : ResourceNames) :
    {α : Type} → ResourceState → RootEffects.Operation α → α → ResourceState → Prop
  | _, before, .wait child, result, after =>
      ResourceAdvance [] before after ∧
        match result with
        | .error _ => after.kernel.rootReaped (names.child child) = before.kernel.rootReaped (names.child child)
        | .ok _ => after.kernel.rootReaped (names.child child) = true
  | _, before, .poll child, result, after =>
      ResourceAdvance [] before after ∧
        match result with
        | .error _ | .ok none =>
            after.kernel.rootReaped (names.child child) = before.kernel.rootReaped (names.child child)
        | .ok (some _) => after.kernel.rootReaped (names.child child) = true
  | _, before, .kill _, _, after => ResourceAdvance [] before after

theorem wait_refines_reaping (names : ResourceNames) (child : IO.Process.Child config)
    (code : UInt32) (before after : ResourceState) (trace : List (Event RootEffects.Operation))
    (execution : Executes (RootEffects.waitProgram child) trace (.ok code))
    (observations : Observes (RootNativeStep names) before trace after) :
    after.kernel.rootReaped (names.child child) = true := by
  cases execution with
  | call execution =>
    cases execution
    cases observations with
    | cons waited rest => cases rest; exact waited.2

theorem poll_refines_reaping (names : ResourceNames) (child : IO.Process.Child config)
    (code : UInt32) (before after : ResourceState) (trace : List (Event RootEffects.Operation))
    (execution : Executes (RootEffects.pollProgram child) trace (.ok (some code)))
    (observations : Observes (RootNativeStep names) before trace after) :
    after.kernel.rootReaped (names.child child) = true := by
  cases execution with
  | call execution =>
    cases execution
    cases observations with
    | cons polled rest => cases rest; exact polled.2

/--
`takeStdin` preserves child identity and returns its exact stdin endpoint. The
retained FILE-backed Handle is never replaced by a reused raw fd; successful
`closeWriteHandle` retires that endpoint. A failing call may also retire it, and
the same retained Handle remains the only permitted retry target.
-/
def StdinNativeStep (names : ResourceNames) :
    {α : Type} → ResourceState → StdinEffects.Operation α → α → ResourceState → Prop
  | _, before, .take original, result, after =>
      ResourceAdvance [] before after ∧
        match result with
        | .error _ => True
        | .ok (handle, child) => names.child child = names.child original ∧
            names.handle handle = names.stdin original ∧ child.pid = original.pid
  | _, before, .close handle, result, after =>
      ResourceAdvance [] before after ∧
        match result with
        | .error _ => True
        | .ok () => after.retired (names.handle handle) = true

/-- Actual transfer and successful Handle retirement discharge the original pipe endpoint. -/
theorem stdin_refines_retirement (names : ResourceNames)
    (original : IO.Process.Child PipedConfig) (child : IO.Process.Child ClosedStdinConfig)
    (handle : IO.FS.Handle) (before transferred after : ResourceState)
    (transferTrace closeTrace : List (Event StdinEffects.Operation))
    (transfer : Executes (StdinEffects.takeProgram original) transferTrace (.ok (handle, child)))
    (transferObserved : Observes (StdinNativeStep names) before transferTrace transferred)
    (close : Executes (StdinEffects.closeProgram handle) closeTrace (.ok ()))
    (closeObserved : Observes (StdinNativeStep names) transferred closeTrace after) :
    names.child child = names.child original ∧ after.retired (names.stdin original) = true := by
  cases transfer with
  | call transfer =>
    cases transfer
    cases transferObserved with
    | cons taken rest =>
      cases rest
      obtain ⟨_, identity, endpoint, _⟩ := taken
      cases close with
      | call closed =>
        cases closed
        cases closeObserved with
        | cons retired rest =>
          cases rest
          exact ⟨identity, endpoint ▸ retired.2⟩

structure StdinBoundary (names : ResourceNames) (semantics : MonadSemantics IO ResourceState)
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop where
  native : ∀ {α} {operation : StdinEffects.Operation α} {before after result},
    semantics.execute (StdinEffects.invoke closeHandle operation) before result after →
      StdinNativeStep names before operation result after

theorem stdin_take_io_refines_identity (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState)
    (boundary : StdinBoundary names semantics closeWriteHandle)
    (original : IO.Process.Child PipedConfig)
    (returned : {pair : IO.FS.Handle × IO.Process.Child ClosedStdinConfig //
      StdinEffects.Transferred pair.2 pair.1}) (before after : ResourceState)
    (execution : semantics.execute (StdinEffects.takeChecked original) before (.ok returned) after) :
    names.child returned.val.2 = names.child original ∧
      names.handle returned.val.1 = names.stdin original := by
  obtain ⟨middle, checked, taken, returnedValue⟩ := semantics.bind_inv execution
  rcases checked with ⟨outcome, certificate⟩
  cases outcome with
  | error error => cases (semantics.pure_inv returnedValue).1
  | ok pair =>
      obtain ⟨value, state⟩ := semantics.pure_inv returnedValue
      cases value
      cases state
      obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (StdinNativeStep names)
        (StdinEffects.invoke closeWriteHandle) boundary.native _ before _ _ taken
      cases followed with
      | call followed =>
          cases followed
          cases observed with
          | cons taken rest => cases rest; exact ⟨taken.2.1, taken.2.2.1⟩

theorem stdin_close_io_refines_retirement (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : StdinBoundary names semantics closeHandle)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (receipt : StdinEffects.Receipt child.pid)
    (before after : ResourceState)
    (execution : semantics.execute (StdinEffects.closeChecked closeHandle child stdin transferred)
      before (.ok receipt) after) : after.retired (names.handle stdin) = true := by
  obtain ⟨middle, checked, closed, returnedValue⟩ := semantics.bind_inv execution
  rcases checked with ⟨outcome, certificate⟩
  cases outcome with
  | error error => cases (semantics.pure_inv returnedValue).1
  | ok closedUnit =>
      cases closedUnit
      obtain ⟨value, state⟩ := semantics.pure_inv returnedValue
      cases value
      cases state
      obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (StdinNativeStep names)
        (StdinEffects.invoke closeHandle) boundary.native _ before _ _ closed
      cases followed with
      | call followed =>
          cases followed
          cases observed with
          | cons closed rest => cases rest; exact closed.2

/-- A native EOF is about the retained pipe object, not merely a completed task. -/
def PumpReadNativeStep (names : ResourceNames) (log : Fd) :
    {α : Type} → ResourceState → PumpEffects.ReadOperation α → α → ResourceState → Prop :=
  fun before operation result after => ResourceAdvance [log] before after ∧
    match operation, result with
    | .read source, .ok bytes => bytes.isEmpty = true → after.eof (names.handle source) = true
    | .read _, .error _ => True
    | .write _ _, _ => True
    | .sink _, _ => True
    | .endCallback, _ => True

private theorem pump_reads_keep_log (names : ResourceNames) (log : Fd) (lease : Nat)
    (before after : ResourceState) (trace : List (Event PumpEffects.ReadOperation))
    (owned : before.descriptors log = some lease)
    (observed : Observes (PumpReadNativeStep names log) before trace after) :
    after.descriptors log = some lease := by
  apply observes_preserves (PumpReadNativeStep names log) (fun state => state.descriptors log = some lease)
    (initial := owned) (observations := observed)
  intro α first last operation result previous observation
  exact (observation.1.descriptors log (by simp)).trans previous

private theorem pump_reads_keep_eof (names : ResourceNames) (log : Fd) (lease : Nat)
    (before after : ResourceState) (trace : List (Event PumpEffects.ReadOperation))
    (drained : before.eof lease = true)
    (observed : Observes (PumpReadNativeStep names log) before trace after) :
    after.eof lease = true := by
  apply observes_preserves (PumpReadNativeStep names log) (fun state => state.eof lease = true)
    (initial := drained) (observations := observed)
  intro α first last operation result previous observation
  exact observation.1.eof lease previous

theorem pump_body_refines_eof (names : ResourceNames) (stream : OutputStream)
    (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool) (count : Nat)
    (before after : ResourceState) (trace : List (Event PumpEffects.ReadOperation))
    (execution : (PumpEffects.machine stream source log hasSink hasEnd).Executes 0 trace (.ok count))
    (observed : Observes (PumpReadNativeStep names log) before trace after) :
    after.eof (names.handle source) = true := by
  obtain ⟨preceding, bytes, empty, exactTrace⟩ := PumpEffects.body_success_drained
    stream source log hasSink hasEnd 0 count trace execution
  rw [exactTrace] at observed
  obtain ⟨middle, _, ended⟩ := observed.split
  cases hasEnd with
  | false =>
      cases ended with
      | cons read rest =>
          cases rest
          exact read.2 empty
  | true =>
      cases ended with
      | cons read rest =>
          exact pump_reads_keep_eof names log (names.handle source) _ _ _ (read.2 empty) rest

/-- The successful fsync and consuming close refer to the same retained log lease. -/
def PumpNativeStep (names : ResourceNames) :
    {α : Type} → ResourceState → PumpEffects.Operation α → α → ResourceState → Prop
  | _, before, .body stream source log hasSink hasEnd, result, after => ∃ nativeTrace,
      (PumpEffects.machine stream source log hasSink hasEnd).Executes 0 nativeTrace result.val ∧
      Observes (PumpReadNativeStep names log) before nativeTrace after
  | _, before, .sync log, result, after => ResourceAdvance [log] before after ∧
      match result with
      | .error _ => True
      | .ok () => ∃ lease, before.descriptors log = some lease ∧ after.synced lease = true
  | _, before, .close log, _, after => ResourceAdvance [] before after ∧
      match before.descriptors log with
      | none => True
      | some lease => after.retired lease = true
  | _, before, .contain, _, after => ResourceAdvance [] before after

theorem pump_refines_retirement (names : ResourceNames) (stream : OutputStream)
    (source : IO.FS.Handle) (log : Fd) (lease : Nat) (hasSink hasEnd : Bool) (count : Nat)
    (before after : ResourceState) (trace : List (Event PumpEffects.Operation))
    (owned : before.descriptors log = some lease)
    (execution : Executes (PumpEffects.program stream source log hasSink hasEnd) trace (.ok count))
    (observed : Observes (PumpNativeStep names) before trace after) :
    after.eof (names.handle source) = true ∧ after.synced lease = true ∧ after.retired lease = true := by
  obtain ⟨body, returned, exactTrace⟩ :=
    PumpEffects.success_exact stream source log hasSink hasEnd count trace execution
  rw [exactTrace] at observed
  cases observed with
  | cons pumped rest =>
    obtain ⟨nativeTrace, bodyExecution, bodyObserved⟩ := pumped
    rw [returned] at bodyExecution
    have drained := pump_body_refines_eof names stream source log hasSink hasEnd count
      before _ nativeTrace bodyExecution bodyObserved
    have retained := pump_reads_keep_log names log lease before _ nativeTrace owned bodyObserved
    cases rest with
    | cons synced rest =>
      obtain ⟨syncAdvance, actualLease, syncBinding, synchronized⟩ := synced
      rw [retained] at syncBinding
      cases Option.some.inj syncBinding
      have retainedAfterSync := (syncAdvance.descriptors log (by simp)).trans retained
      cases rest with
      | cons closed rest =>
        cases rest
        obtain ⟨closeAdvance, retired⟩ := closed
        simp only [retainedAfterSync] at retired
        exact ⟨closeAdvance.eof _ (syncAdvance.eof _ drained),
          closeAdvance.synced _ synchronized, retired⟩

/--
Each successful descriptor-relative unlink establishes that exact private name's
absence; ENOENT is also an absence observation. Close diagnostics are allowed to
consume the lease, so the production transfer marker forbids a raw-fd retry.
-/
def DirectoryNativeStep (ownedDirectory : Fd) :
    {α : Type} → ResourceState → RuntimeDirectoryEffects.Operation α → α → ResourceState → Prop
  | _, before, .remove directory name _, result, after =>
      match result with
      | .error _ => True
      | .ok () => directory = ownedDirectory → ResourceAdvance [ownedDirectory] before after ∧
          ∃ lease, before.descriptors directory = some lease ∧ after.missing lease name = true
  | _, before, .publishRelease, _, after => ResourceAdvance [ownedDirectory] before after
  | _, before, .close directory, result, after =>
      match result with
      | .error _ => True
      | .ok () => directory = ownedDirectory → ResourceAdvance [] before after ∧
          ∃ lease, before.descriptors directory = some lease ∧ after.retired lease = true

structure DirectoryBoundary (io : MonadSemantics IO ResourceState) (directory : Fd)
    (closeDescriptor : Fd → IO (SysResult Unit)) : Prop where
  unlink : UnlinkBoundary io directory
  close : ∀ {before after}, io.execute (closeDescriptor directory) before (.ok ()) after →
    ResourceAdvance [] before after ∧
      ∃ lease, before.descriptors directory = some lease ∧ after.retired lease = true

theorem directory_invoke_refines
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (directory : Fd) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (catching : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO)
      memory.atomic)
    (native : DirectoryBoundary io directory closeDescriptor)
    {α : Type} (operation : RuntimeDirectoryEffects.Operation α)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) (result : α)
    (execution : memory.atomic.execute
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor operation) before result after) :
    DirectoryNativeStep directory before.1 operation result after.1 := by
  cases operation with
  | remove actual name action =>
    cases result with
    | error error => trivial
    | ok result =>
      cases result
      intro same
      subst actual
      have original := catch_error_success memory.atomic catching _ _ _ _ _ execution
      obtain ⟨_, removed⟩ := memory.lift_inv original
      exact unlink_io_success_frame io runtime directory native.unlink name action before.1 after.1 removed
  | publishRelease =>
    have unchanged := memory.set_inv execution
    exact (congrArg Prod.fst unchanged).symm ▸ ResourceAdvance.refl [directory] before.1
  | close actual =>
    cases result with
    | error error => trivial
    | ok result =>
      cases result
      intro same
      subst actual
      have original := catch_error_success memory.atomic catching _ _ _ _ _ execution
      obtain ⟨closedAt, closed, ran, returned⟩ := memory.atomic.bind_inv original
      obtain ⟨_, closedExecution⟩ := memory.lift_inv ran
      cases closed with
      | error error => cases (memory.atomic.pure_inv returned).1
      | ok closed =>
        cases closed
        obtain ⟨_, state⟩ := memory.atomic.pure_inv returned
        cases state
        exact native.close closedExecution

theorem directory_refines_retirement (directory : Fd) (lease : Nat) (readyName : String)
    (before after : ResourceState) (trace : List (Event RuntimeDirectoryEffects.Operation))
    (owned : before.descriptors directory = some lease)
    (execution : Executes (RuntimeDirectoryEffects.program directory readyName) trace (.ok ()))
    (observed : Observes (DirectoryNativeStep directory) before trace after) :
    after.missing lease readyName = true ∧
      after.missing lease (ProcessGuard.readyTemporaryName readyName) = true ∧ after.retired lease = true := by
  rw [RuntimeDirectoryEffects.success_closed directory readyName trace execution] at observed
  cases observed with
  | cons ready rest =>
    have ready := ready rfl
    obtain ⟨readyAdvance, actualLease, readyBinding, readyGone⟩ := ready
    rw [owned] at readyBinding
    cases Option.some.inj readyBinding
    have afterReady := (readyAdvance.descriptors directory (by simp)).trans owned
    cases rest with
    | cons temporary rest =>
      have temporary := temporary rfl
      obtain ⟨temporaryAdvance, actualLease, temporaryBinding, temporaryGone⟩ := temporary
      rw [afterReady] at temporaryBinding
      cases Option.some.inj temporaryBinding
      have afterTemporary := (temporaryAdvance.descriptors directory (by simp)).trans afterReady
      cases rest with
      | cons published rest =>
        have beforeClose := (published.descriptors directory (by simp)).trans afterTemporary
        cases rest with
        | cons closed rest =>
          cases rest
          have closed := closed rfl
          obtain ⟨closeAdvance, actualLease, closeBinding, retired⟩ := closed
          rw [beforeClose] at closeBinding
          cases Option.some.inj closeBinding
          exact ⟨closeAdvance.missing _ _ (published.missing _ _ (temporaryAdvance.missing _ _ readyGone)),
            closeAdvance.missing _ _ (published.missing _ _ temporaryGone), retired⟩

theorem directory_refines_frame (directory : Fd) (readyName : String)
    (before after : ResourceState) (trace : List (Event RuntimeDirectoryEffects.Operation))
    (execution : Executes (RuntimeDirectoryEffects.program directory readyName) trace (.ok ()))
    (observed : Observes (DirectoryNativeStep directory) before trace after) :
    ResourceAdvance [] before after := by
  rw [RuntimeDirectoryEffects.success_closed directory readyName trace execution] at observed
  cases observed with
  | cons ready rest =>
    cases rest with
    | cons temporary rest =>
      cases rest with
      | cons published rest =>
        cases rest with
        | cons closed done =>
          cases done
          exact ResourceAdvance.trans [] _ _ _ (ResourceAdvance.forget _ _ _ (ready rfl).1)
            (ResourceAdvance.trans [] _ _ _ (ResourceAdvance.forget _ _ _ (temporary rfl).1)
              (ResourceAdvance.trans [] _ _ _ (ResourceAdvance.forget _ _ _ published) (closed rfl).1))

def DirectoryRetired (lease : Nat) (readyName : String) (state : ResourceState) : Prop :=
  state.missing lease readyName = true ∧
    state.missing lease (ProcessGuard.readyTemporaryName readyName) = true ∧ state.retired lease = true

/-- Cache entries preserve the physical meaning of their stored successful result. -/
def DirectoryCacheInvariant (directory : Fd) (lease : Nat) (readyName : String)
    (world : ResourceState) : RuntimeDirectoryEffects.CacheState directory readyName → Prop
  | .owned => world.descriptors directory = some lease
  | .releaseInProgress => True
  | .released result => result.value = .ok () → DirectoryRetired lease readyName world

def DirectoryCacheFrame (directory : Fd) (readyName : String) :
    RuntimeDirectoryEffects.CacheState directory readyName → ResourceState → ResourceState → Prop
  | .owned, before, after => ResourceAdvance [directory] before after
  | .releaseInProgress, before, after | .released _, before, after => ResourceAdvance [] before after

theorem DirectoryCacheInvariant.advance (directory : Fd) (lease : Nat) (readyName : String)
    (state : RuntimeDirectoryEffects.CacheState directory readyName) (before after : ResourceState)
    (valid : DirectoryCacheInvariant directory lease readyName before state)
    (frame : DirectoryCacheFrame directory readyName state before after) :
    DirectoryCacheInvariant directory lease readyName after state := by
  cases state with
  | owned => exact (frame.descriptors _ (by simp)).trans valid
  | releaseInProgress => trivial
  | released result =>
      intro success
      obtain ⟨ready, temporary, retired⟩ := valid success
      exact ⟨frame.missing _ _ ready, frame.missing _ _ temporary, frame.retired _ retired⟩

theorem directory_cache_refines_retirement
    (semantics : MonadSemantics IO ResourceState) (directory : Fd) (lease : Nat) (readyName : String)
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState semantics)
    (invoke : {α : Type} → RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO α)
    (leaf : ∀ {α} {operation : RuntimeDirectoryEffects.Operation α} {before after result},
      memory.atomic.execute (invoke operation) before result after →
        DirectoryNativeStep directory before.1 operation result after.1)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (result : RuntimeDirectoryEffects.Result directory readyName)
    (initial : DirectoryCacheInvariant directory lease readyName before.1 before.2)
    (execution : memory.atomic.execute (RuntimeDirectoryEffects.cached directory readyName invoke)
      before result after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 ∧
      (result.value = .ok () → DirectoryRetired lease readyName after.1) := by
  obtain ⟨loaded, current, read, remaining⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, state⟩ := memory.get_inv read
  cases state
  rcases before with ⟨world, currentState⟩
  dsimp only at same initial remaining
  subst current
  cases currentState with
  | released cached =>
      obtain ⟨returned, state⟩ := memory.atomic.pure_inv remaining
      cases returned
      cases state
      exact ⟨initial, initial⟩
  | releaseInProgress =>
      obtain ⟨returned, state⟩ := memory.atomic.pure_inv remaining
      cases returned
      cases state
      exact ⟨trivial, by intro impossible; cases impossible⟩
  | owned =>
      obtain ⟨completedAt, completed, ran, published⟩ := memory.atomic.bind_inv remaining
      obtain ⟨trace, followed, observed⟩ := Program.interpret_refines memory.atomic
        (fun (before : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
          operation result (after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName) =>
            DirectoryNativeStep directory before.1 operation result after.1)
        invoke leaf _ (world, .owned) completedAt completed ran
      have physical := Memory.observations_project (DirectoryNativeStep directory) observed
      obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv published
      cases storedUnit
      have storedState := memory.set_inv stored
      obtain ⟨returnedValue, finalState⟩ := memory.atomic.pure_inv returned
      cases returnedValue
      cases finalState
      rw [storedState]
      constructor <;> intro success <;>
        exact directory_refines_retirement directory lease readyName world completedAt.1 trace
          initial (success ▸ followed) physical

theorem directory_cache_success_frame
    (io : MonadSemantics IO ResourceState) (directory : Fd) (readyName : String)
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (invoke : {α : Type} → RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO α)
    (leaf : ∀ {α} {operation : RuntimeDirectoryEffects.Operation α} {before after result},
      memory.atomic.execute (invoke operation) before result after →
        DirectoryNativeStep directory before.1 operation result after.1)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (result : RuntimeDirectoryEffects.Result directory readyName)
    (execution : memory.atomic.execute (RuntimeDirectoryEffects.cached directory readyName invoke) before result after)
    (success : result.value = .ok ()) : ResourceAdvance [] before.1 after.1 := by
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases current with
  | released cached =>
    obtain ⟨_, state⟩ := memory.atomic.pure_inv continued
    rw [state]
    exact ResourceAdvance.refl [] _
  | releaseInProgress =>
    obtain ⟨value, _⟩ := memory.atomic.pure_inv continued
    cases value
    cases success
  | owned =>
    obtain ⟨completedAt, completed, ran, published⟩ := memory.atomic.bind_inv continued
    obtain ⟨trace, followed, observed⟩ := Program.interpret_refines memory.atomic
      (fun before operation result after => DirectoryNativeStep directory before.1 operation result after.1)
      invoke leaf _ before completedAt completed ran
    obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv published
    cases storedUnit
    have storedState := memory.set_inv stored
    obtain ⟨returnedValue, finalState⟩ := memory.atomic.pure_inv returned
    cases returnedValue
    rw [finalState, storedState]
    exact directory_refines_frame directory readyName before.1 completedAt.1 trace (success ▸ followed)
      (Memory.observations_project (DirectoryNativeStep directory) observed)

/-- Mutex replay carries the same physical postcondition as the initial cleanup execution. -/
theorem directory_mutex_refines_retirement
    (semantics : MonadSemantics IO ResourceState) (directory : Fd) (lease : Nat) (readyName : String)
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState semantics)
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName))
    (invoke : {α : Type} → RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO α)
    (leaf : ∀ {α} {operation : RuntimeDirectoryEffects.Operation α} {before after result},
      memory.atomic.execute (invoke operation) before result after →
        DirectoryNativeStep directory before.1 operation result after.1)
    (before after : ResourceState) (result : RuntimeDirectoryEffects.Result directory readyName)
    (initial : ∀ lockedBefore state, memory.enter mutex before lockedBefore →
      memory.contents mutex lockedBefore state →
        DirectoryCacheInvariant directory lease readyName lockedBefore state)
    (unlocked : ∀ lockedAfter, memory.leave mutex lockedAfter after → ResourceAdvance [] lockedAfter after)
    (execution : semantics.execute
      (mutex.atomically (RuntimeDirectoryEffects.cached directory readyName invoke)) before result after)
    (success : result.value = .ok ()) : DirectoryRetired lease readyName after := by
  obtain ⟨lockedBefore, lockedAfter, current, final, entered, left, loaded, _, ran⟩ := memory.lock_inv execution
  obtain ⟨ready, temporary, retired⟩ :=
    (directory_cache_refines_retirement semantics directory lease readyName memory invoke leaf
      (lockedBefore, current) (lockedAfter, final) result (initial lockedBefore current entered loaded) ran).2 success
  have frame := unlocked lockedAfter left
  exact ⟨frame.missing _ _ ready, frame.missing _ _ temporary, frame.retired _ retired⟩

/-- Every finite history of serialized calls maintains the shared cache's physical invariant. -/
theorem directory_history_preserves
    (semantics : MonadSemantics IO ResourceState) (directory : Fd) (lease : Nat) (readyName : String)
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState semantics)
    (invoke : {α : Type} → RuntimeDirectoryEffects.Operation α →
      Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO α)
    (leaf : ∀ {α} {operation : RuntimeDirectoryEffects.Operation α} {before after result},
      memory.atomic.execute (invoke operation) before result after →
        DirectoryNativeStep directory before.1 operation result after.1)
    (before after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (initial : DirectoryCacheInvariant directory lease readyName before.1 before.2)
    (history : Memory.History memory.atomic (RuntimeDirectoryEffects.cached directory readyName invoke)
      (DirectoryCacheFrame directory readyName) before after) :
    DirectoryCacheInvariant directory lease readyName after.1 after.2 := by
  exact history.preserves memory.atomic (RuntimeDirectoryEffects.cached directory readyName invoke)
    (DirectoryCacheFrame directory readyName) (DirectoryCacheInvariant directory lease readyName)
    (fun first last result valid executed =>
      (directory_cache_refines_retirement semantics directory lease readyName memory invoke leaf
        first last result valid executed).1)
    (DirectoryCacheInvariant.advance directory lease readyName) initial

structure DirectoryControlInvariant (io : MonadSemantics IO ResourceState)
    (directory : Fd) (lease : Nat) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io) : Prop where
  native : DirectoryBoundary io directory closeDescriptor
  catching : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic
  owned : ∀ world state, memory.contents mutex world state → DirectoryCacheInvariant directory lease readyName world state
  enter : ∀ before after, memory.enter mutex before after → ResourceAdvance [] before after
  unlock : ∀ before after, memory.leave mutex before after → ResourceAdvance [] before after

theorem directory_history_from_owned (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (directory : Fd) (lease : Nat) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (catching : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (native : DirectoryBoundary io directory closeDescriptor)
    (initial : ResourceState) (after : ResourceState × RuntimeDirectoryEffects.CacheState directory readyName)
    (owned : initial.descriptors directory = some lease)
    (history : Memory.History memory.atomic (RuntimeDirectoryEffects.cached directory readyName
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) (DirectoryCacheFrame directory readyName)
      (initial, .owned) after) : DirectoryCacheInvariant directory lease readyName after.1 after.2 :=
  directory_history_preserves io directory lease readyName memory _
    (fun {_} {operation} {before} {after} {result} executed =>
      directory_invoke_refines io runtime directory readyName closeDescriptor memory catching native operation before after result executed)
    (initial, .owned) after owned history

theorem DirectoryControlInvariant.from_history (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (directory : Fd) (lease : Nat) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (catching : CatchBoundary (Std.AtomicT (RuntimeDirectoryEffects.CacheState directory readyName) IO) memory.atomic)
    (native : DirectoryBoundary io directory closeDescriptor) (frames : CellFrames io memory)
    (initial : ResourceState) (owned : initial.descriptors directory = some lease)
    (histories : ∀ world state, memory.contents mutex world state →
      Memory.History memory.atomic (RuntimeDirectoryEffects.cached directory readyName
        (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor)) (DirectoryCacheFrame directory readyName)
        (initial, .owned) (world, state)) :
    DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory := {
  native := native
  catching := catching
  owned := fun world state contents => directory_history_from_owned io runtime directory lease readyName closeDescriptor
    memory catching native initial (world, state) owned (histories world state contents)
  enter := frames.enter mutex
  unlock := frames.leave mutex
}

theorem directory_mutex_success_frame
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (directory : Fd) (lease : Nat) (readyName : String) (closeDescriptor : Fd → IO (SysResult Unit))
    (memory : Memory.Boundary (RuntimeDirectoryEffects.CacheState directory readyName) ResourceState io)
    (mutex : Std.Mutex (RuntimeDirectoryEffects.CacheState directory readyName))
    (control : DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory)
    (before after : ResourceState) (result : RuntimeDirectoryEffects.Result directory readyName)
    (execution : io.execute (mutex.atomically (RuntimeDirectoryEffects.cached directory readyName
      (RuntimeDirectoryEffects.invoke directory readyName closeDescriptor))) before result after)
    (success : result.value = .ok ()) : ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  have frame := directory_cache_success_frame io directory readyName memory _
    (fun {_} {operation} {before} {after} {result} executed =>
      directory_invoke_refines io runtime directory readyName closeDescriptor memory control.catching control.native
        operation before after result executed)
    (first, initial) (last, final) result ran success
  exact ResourceAdvance.trans [] _ _ _ (control.enter before first entered)
    (ResourceAdvance.trans [] _ _ _ frame (control.unlock last after left))

structure RootBoundary (names : ResourceNames) (semantics : MonadSemantics IO ResourceState) : Prop where
  native : ∀ {α} {operation : RootEffects.Operation α} {before after result},
    semantics.execute (RootEffects.invoke operation) before result after →
      RootNativeStep names before operation result after

/-- A positive return from the actual checked wait identifies and reaps its supplied Child. -/
theorem wait_io_refines_reaping (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState) (boundary : RootBoundary names semantics)
    (child : IO.Process.Child config) (observation : RootEffects.Observation)
    (before after : ResourceState)
    (execution : semantics.execute (RootEffects.waitChecked child) before (.ok observation) after) :
    observation.pid = child.pid ∧ after.kernel.rootReaped (names.child child) = true := by
  obtain ⟨middle, checked, waited, returned⟩ := semantics.bind_inv execution
  rcases checked with ⟨result, certificate⟩
  cases result with
  | error error =>
      have impossible := (semantics.pure_inv returned).1
      cases impossible
  | ok code =>
      obtain ⟨equal, states⟩ := semantics.pure_inv returned
      cases states
      cases equal
      obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (RootNativeStep names)
        RootEffects.invoke boundary.native _ before _ _ waited
      exact ⟨rfl, wait_refines_reaping names child code _ _ trace followed observed⟩

theorem poll_io_refines_reaping (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState) (boundary : RootBoundary names semantics)
    (child : IO.Process.Child config) (observation : RootEffects.Observation)
    (before after : ResourceState)
    (execution : semantics.execute (RootEffects.pollChecked child) before (.ok (some observation)) after) :
    observation.pid = child.pid ∧ after.kernel.rootReaped (names.child child) = true := by
  obtain ⟨middle, checked, polled, returned⟩ := semantics.bind_inv execution
  rcases checked with ⟨result, certificate⟩
  cases result with
  | error error =>
      have impossible := (semantics.pure_inv returned).1
      cases impossible
  | ok value =>
      cases value with
      | none =>
          have impossible := (semantics.pure_inv returned).1
          cases impossible
      | some code =>
          obtain ⟨equal, states⟩ := semantics.pure_inv returned
          cases states
          cases equal
          obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (RootNativeStep names)
            RootEffects.invoke boundary.native _ before _ _ polled
          exact ⟨rfl, poll_refines_reaping names child code _ _ trace followed observed⟩

/-- Physical interpretation of the exact observation stored behind a root mutex. -/
def RootCacheInvariant (pid : UInt32) (identity : Nat) (world : ResourceState) :
    Option RootEffects.Observation → Prop
  | none => world.kernel.currentPid pid = some identity ∧ world.kernel.rootReaped identity = false
  | some observation => observation.pid = pid ∧ world.kernel.rootReaped identity = true

theorem RootCacheInvariant.advance (pid : UInt32) (identity : Nat)
    (before after : ResourceState) (cached : Option RootEffects.Observation)
    (initial : RootCacheInvariant pid identity before cached) (frame : ResourceAdvance [] before after)
    (exclusive : cached = none → after.kernel.rootReaped identity = before.kernel.rootReaped identity) :
    RootCacheInvariant pid identity after cached := by
  cases cached with
  | none =>
    have live := (exclusive rfl).trans initial.2
    exact ⟨frame.kernel.unreapedPid pid identity initial.1 initial.2 live, live⟩
  | some observation => exact ⟨initial.1, frame.kernel.reaped identity initial.2⟩

/-- Native child-cell lock transitions while the caller retains root-reaping authority. -/
structure ReapCellFrames (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (identity : Nat) : Prop where
  enter : ∀ mutex before after, memory.enter mutex before after →
    ResourceAdvance [] before after ∧ after.kernel.rootReaped identity = before.kernel.rootReaped identity
  leave : ∀ mutex before after, memory.leave mutex before after →
    ResourceAdvance [] before after ∧ after.kernel.rootReaped identity = before.kernel.rootReaped identity

theorem cell_read_preserves_root (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (identity : Nat) (native : ReapCellFrames io memory identity)
    (mutex : Std.Mutex cell) (before after : ResourceState) (value : cell)
    (execution : io.execute (mutex.atomically get) before value after) :
    ResourceAdvance [] before after ∧ after.kernel.rootReaped identity = before.kernel.rootReaped identity := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  have same := congrArg Prod.fst (memory.get_inv ran).2
  dsimp only at same
  subst last
  have firstFrame := native.enter mutex before first entered
  have lastFrame := native.leave mutex first after left
  exact ⟨firstFrame.1.trans [] _ _ _ lastFrame.1, lastFrame.2.trans firstFrame.2⟩

theorem cell_try_read_preserves_root (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (identity : Nat) (native : ReapCellFrames io memory identity)
    (mutex : Std.Mutex cell) (before after : ResourceState) (value : Option cell)
    (execution : io.execute (mutex.tryAtomically get) before value after) :
    ResourceAdvance [] before after ∧ after.kernel.rootReaped identity = before.kernel.rootReaped identity := by
  cases value with
  | none =>
    have same := memory.try_none_inv execution
    subst after
    exact ⟨ResourceAdvance.refl [] before, rfl⟩
  | some value =>
    obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.try_lock_inv execution
    have same := congrArg Prod.fst (memory.get_inv ran).2
    dsimp only at same
    subst last
    have firstFrame := native.enter mutex before first entered
    have lastFrame := native.leave mutex first after left
    exact ⟨firstFrame.1.trans [] _ _ _ lastFrame.1, lastFrame.2.trans firstFrame.2⟩

theorem wait_sample_refines (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (boundary : RootBoundary names io)
    (child : IO.Process.Child config) (pid : UInt32) (identity : Nat)
    (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (before after : ResourceState) (result : Except IO.Error RootEffects.Observation)
    (initial : RootCacheInvariant pid identity before none)
    (execution : io.execute (RootEffects.waitChecked child) before result after) :
    match result with
    | .error _ => RootCacheInvariant pid identity after none
    | .ok observation => RootCacheInvariant pid identity after (some observation) := by
  cases result with
  | ok observation =>
      obtain ⟨selected, reaped⟩ := wait_io_refines_reaping names io boundary child observation before after execution
      exact ⟨selected.trans samePid, sameIdentity ▸ reaped⟩
  | error error =>
      obtain ⟨middle, checked, waited, returned⟩ := io.bind_inv execution
      rcases checked with ⟨result, certificate⟩
      cases result with
      | ok code => cases (io.pure_inv returned).1
      | error actualError =>
          obtain ⟨value, state⟩ := io.pure_inv returned
          cases value
          cases state
          obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io (RootNativeStep names)
            RootEffects.invoke boundary.native _ before _ _ waited
          cases followed with
          | call followed =>
              cases followed
              cases observed with
              | cons observed rest =>
                  cases rest
                  obtain ⟨advance, notReaped⟩ := observed
                  rw [sameIdentity] at notReaped
                  have live := notReaped.trans initial.2
                  exact ⟨advance.kernel.unreapedPid pid identity initial.1 initial.2 live, live⟩

theorem poll_sample_refines (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (boundary : RootBoundary names io)
    (child : IO.Process.Child config) (pid : UInt32) (identity : Nat)
    (samePid : child.pid = pid) (sameIdentity : names.child child = identity)
    (before after : ResourceState) (result : Except IO.Error (Option RootEffects.Observation))
    (initial : RootCacheInvariant pid identity before none)
    (execution : io.execute (RootEffects.pollChecked child) before result after) :
    match result with
    | .error _ | .ok none => RootCacheInvariant pid identity after none
    | .ok (some observation) => RootCacheInvariant pid identity after (some observation) := by
  have noReap : ∀ first last, ResourceAdvance [] first last →
      last.kernel.rootReaped identity = first.kernel.rootReaped identity →
      RootCacheInvariant pid identity first none → RootCacheInvariant pid identity last none := by
    intro first last advance unchanged initial
    have live := unchanged.trans initial.2
    exact ⟨advance.kernel.unreapedPid pid identity initial.1 initial.2 live, live⟩
  obtain ⟨sampledAt, checked, polled, returned⟩ := io.bind_inv execution
  rcases checked with ⟨result, certificate⟩
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io (RootNativeStep names)
    RootEffects.invoke boundary.native _ before sampledAt ⟨result, certificate⟩ polled
  cases followed with
  | call followed =>
    cases followed
    cases observed with
    | cons sampled rest =>
      cases rest
      cases result with
      | error error =>
        obtain ⟨same, unchanged⟩ := io.pure_inv returned
        cases same
        cases unchanged
        exact noReap before after sampled.1 (sameIdentity ▸ sampled.2) initial
      | ok result =>
        cases result with
        | none =>
          obtain ⟨same, unchanged⟩ := io.pure_inv returned
          cases same
          cases unchanged
          exact noReap before after sampled.1 (sameIdentity ▸ sampled.2) initial
        | some code =>
          obtain ⟨same, unchanged⟩ := io.pure_inv returned
          cases same
          cases unchanged
          exact ⟨samePid, sameIdentity ▸ sampled.2⟩

theorem root_cache_refines_reaping {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error RootEffects.Observation))
    (sampleRefines : ∀ before after result, RootCacheInvariant pid identity before none →
      io.execute sample before result after →
        match result with
        | .error _ => RootCacheInvariant pid identity after none
        | .ok observation => RootCacheInvariant pid identity after (some observation))
    (before after : ResourceState × Option RootEffects.Observation)
    (result : Except error RootEffects.Observation)
    (initial : RootCacheInvariant pid identity before.1 before.2)
    (execution : memory.atomic.execute (RootEffects.waitCached sample) before result after) :
    RootCacheInvariant pid identity after.1 after.2 ∧
      (∀ observation, result = .ok observation →
        observation.pid = pid ∧ after.1.kernel.rootReaped identity = true) := by
  obtain ⟨loaded, current, read, remaining⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, state⟩ := memory.get_inv read
  cases state
  rcases before with ⟨world, currentState⟩
  dsimp only at same initial remaining
  subst current
  cases currentState with
  | some observation =>
      obtain ⟨returned, state⟩ := memory.atomic.pure_inv remaining
      cases returned
      cases state
      exact ⟨initial, by intro actual equal; cases equal; exact initial⟩
  | none =>
      obtain ⟨sampledAt, sampled, ran, continued⟩ := memory.atomic.bind_inv remaining
      obtain ⟨retained, sampledExecution⟩ := memory.lift_inv ran
      have sampledValid := sampleRefines world sampledAt.1 sampled initial sampledExecution
      cases sampled with
      | error error =>
          obtain ⟨returned, state⟩ := memory.atomic.pure_inv continued
          cases returned
          cases state
          exact ⟨by simpa only [retained] using sampledValid,
            by intro observation impossible; cases impossible⟩
      | ok observation =>
          obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv continued
          cases storedUnit
          have storedState := memory.set_inv stored
          obtain ⟨returnedValue, finalState⟩ := memory.atomic.pure_inv returned
          cases returnedValue
          cases finalState
          rw [storedState]
          exact ⟨sampledValid, by intro actual equal; cases equal; exact sampledValid⟩

theorem root_poll_cache_refines_reaping {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error (Option RootEffects.Observation)))
    (sampleRefines : ∀ before after result, RootCacheInvariant pid identity before none →
      io.execute sample before result after →
        match result with
        | .error _ | .ok none => RootCacheInvariant pid identity after none
        | .ok (some observation) => RootCacheInvariant pid identity after (some observation))
    (before after : ResourceState × Option RootEffects.Observation)
    (result : Except error (Option RootEffects.Observation))
    (initial : RootCacheInvariant pid identity before.1 before.2)
    (execution : memory.atomic.execute (RootEffects.pollCached sample) before result after) :
    RootCacheInvariant pid identity after.1 after.2 ∧
      (∀ observation, result = .ok (some observation) →
        observation.pid = pid ∧ after.1.kernel.rootReaped identity = true) := by
  obtain ⟨loaded, current, read, remaining⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, state⟩ := memory.get_inv read
  cases state
  rcases before with ⟨world, currentState⟩
  dsimp only at same initial remaining
  subst current
  cases currentState with
  | some observation =>
      obtain ⟨returned, state⟩ := memory.atomic.pure_inv remaining
      cases returned
      cases state
      exact ⟨initial, by intro actual equal; cases equal; exact initial⟩
  | none =>
      obtain ⟨sampledAt, sampled, ran, continued⟩ := memory.atomic.bind_inv remaining
      obtain ⟨retained, sampledExecution⟩ := memory.lift_inv ran
      have sampledValid := sampleRefines world sampledAt.1 sampled initial sampledExecution
      cases sampled with
      | error error =>
          obtain ⟨returned, state⟩ := memory.atomic.pure_inv continued
          cases returned
          cases state
          exact ⟨by simpa only [retained] using sampledValid,
            by intro observation impossible; cases impossible⟩
      | ok sampled =>
        cases sampled with
        | none =>
          obtain ⟨returned, state⟩ := memory.atomic.pure_inv continued
          cases returned
          cases state
          exact ⟨by simpa only [retained] using sampledValid,
            by intro observation impossible; cases impossible⟩
        | some observation =>
          obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv continued
          cases storedUnit
          have storedState := memory.set_inv stored
          obtain ⟨returnedValue, finalState⟩ := memory.atomic.pure_inv returned
          cases returnedValue
          cases finalState
          rw [storedState]
          exact ⟨sampledValid, by intro actual equal; cases equal; exact sampledValid⟩

def RootKnowledgeInvariant (pid : UInt32) (identity : Nat) (world : ResourceState)
    (cached : Option RootEffects.Observation) : Prop :=
  ∀ observation, cached = some observation → observation.pid = pid ∧ world.kernel.rootReaped identity = true

theorem root_cache_refines_knowledge {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error RootEffects.Observation))
    (sampleRefines : ∀ before after observation, io.execute sample before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (result : Except error RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (execution : memory.atomic.execute (RootEffects.waitCached sample) before result after) :
    RootKnowledgeInvariant pid identity after.1 after.2 ∧
      (∀ observation, result = .ok observation → observation.pid = pid ∧ after.1.kernel.rootReaped identity = true) := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some observation =>
    obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
    cases value
    cases state
    exact ⟨initial, by intro actual sameResult; cases sameResult; exact initial observation same.symm⟩
  | none =>
    obtain ⟨sampledAt, sampled, sampledExecution, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨unchanged, sampledExecution⟩ := memory.lift_inv sampledExecution
    cases sampled with
    | error error =>
      obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
      cases value
      cases state
      refine ⟨?_, by intro observation impossible; cases impossible⟩
      intro observation observed
      rw [unchanged, ← same] at observed
      cases observed
    | ok observation =>
      have observed := sampleRefines before.1 sampledAt.1 observation sampledExecution
      obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv continued
      cases storedUnit
      have stored := memory.set_inv stored
      obtain ⟨value, state⟩ := memory.atomic.pure_inv returned
      cases value
      rw [state, stored]
      constructor
      · intro actual same
        cases Option.some.inj same
        exact observed

      · intro actual same
        cases Except.ok.inj same
        exact observed

theorem root_poll_cache_refines_knowledge {error : Type}
    (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat) (sample : IO (Except error (Option RootEffects.Observation)))
    (sampleRefines : ∀ before after observation, io.execute sample before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (result : Except error (Option RootEffects.Observation))
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (execution : memory.atomic.execute (RootEffects.pollCached sample) before result after) :
    RootKnowledgeInvariant pid identity after.1 after.2 ∧
      (∀ observation, result = .ok (some observation) → observation.pid = pid ∧ after.1.kernel.rootReaped identity = true) := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some observation =>
    obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
    cases value
    cases state
    exact ⟨initial, by intro actual sameResult; cases sameResult; exact initial observation same.symm⟩
  | none =>
    obtain ⟨sampledAt, sampled, sampledExecution, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨unchanged, sampledExecution⟩ := memory.lift_inv sampledExecution
    cases sampled with
    | error error =>
      obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
      cases value
      cases state
      refine ⟨?_, by intro observation impossible; cases impossible⟩
      intro observation observed
      rw [unchanged, ← same] at observed
      cases observed
    | ok sampled =>
      cases sampled with
      | none =>
        obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
        cases value
        cases state
        refine ⟨?_, by intro observation impossible; cases impossible⟩
        intro observation observed
        rw [unchanged, ← same] at observed
        cases observed
      | some observation =>
        have observed := sampleRefines before.1 sampledAt.1 observation sampledExecution
        obtain ⟨storedAt, ignored, stored, returned⟩ := memory.atomic.bind_inv continued
        cases ignored
        obtain ⟨value, state⟩ := memory.atomic.pure_inv returned
        cases value
        cases state
        have stored := memory.set_inv stored
        rw [stored]
        constructor
        · intro actual same
          cases Option.some.inj same
          exact observed
        · intro actual same
          cases Option.some.inj (Except.ok.inj same)
          exact observed
theorem root_poll_cache_frame {error : Type} (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (sample : IO (Except error (Option RootEffects.Observation)))
    (sampleFrame : ∀ before after result, io.execute sample before result after → ResourceAdvance [] before after)
    (before after : ResourceState × Option RootEffects.Observation)
    (result : Except error (Option RootEffects.Observation))
    (execution : memory.atomic.execute (RootEffects.pollCached sample) before result after) :
    ResourceAdvance [] before.1 after.1 := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨_, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some observation =>
    have same := congrArg Prod.fst (memory.atomic.pure_inv continued).2
    exact same ▸ ResourceAdvance.refl [] before.1
  | none =>
    obtain ⟨sampledAt, sampled, sampledExecution, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨_, sampledExecution⟩ := memory.lift_inv sampledExecution
    have frame := sampleFrame before.1 sampledAt.1 sampled sampledExecution
    have same : after.1 = sampledAt.1 := by
      cases sampled with
      | error error => exact congrArg Prod.fst (memory.atomic.pure_inv continued).2
      | ok sampled =>
        cases sampled with
        | none => exact congrArg Prod.fst (memory.atomic.pure_inv continued).2
        | some observation =>
          obtain ⟨storedAt, ignored, stored, returned⟩ := memory.atomic.bind_inv continued
          cases ignored
          have stored := memory.set_inv stored
          have storedWorld := congrArg Prod.fst stored
          dsimp only at storedWorld
          exact (congrArg Prod.fst (memory.atomic.pure_inv returned).2).trans
            storedWorld
    exact same ▸ frame

theorem root_try_poll_frame {error : Type} (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io) (frames : CellFrames io memory)
    (mutex : Std.Mutex (Option RootEffects.Observation)) (sample : IO (Except error (Option RootEffects.Observation)))
    (sampleFrame : ∀ before after result, io.execute sample before result after → ResourceAdvance [] before after)
    (before after : ResourceState) (result : Except error (Option RootEffects.Observation))
    (execution : io.execute (RootEffects.tryPollCached mutex sample) before result after) : ResourceAdvance [] before after := by
  obtain ⟨triedAt, tried, attempted, returned⟩ := io.bind_inv execution
  cases tried with
  | none =>
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    exact memory.try_none_inv attempted ▸ ResourceAdvance.refl [] before
  | some result =>
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.try_lock_inv attempted
    have body := root_poll_cache_frame io memory sample sampleFrame (first, initial) (last, final) result ran
    exact (frames.enter mutex before first entered).trans [] _ _ _
      (body.trans [] _ _ _ (frames.leave mutex last after left))

inductive RootHistory (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (wait : IO (Except Error RootEffects.Observation))
    (poll startup : IO (Except IO.Error (Option RootEffects.Observation))) :
    (ResourceState × Option RootEffects.Observation) → (ResourceState × Option RootEffects.Observation) → Prop where
  | initial : RootHistory io memory wait poll startup state state
  | wait : RootHistory io memory wait poll startup first before →
      memory.atomic.execute (RootEffects.waitCached wait) before result after →
      RootHistory io memory wait poll startup first after
  | poll : RootHistory io memory wait poll startup first before →
      memory.atomic.execute (RootEffects.pollCached poll) before result after →
      RootHistory io memory wait poll startup first after
  | startup : RootHistory io memory wait poll startup first before →
      memory.atomic.execute (RootEffects.pollCached startup) before result after →
      RootHistory io memory wait poll startup first after
  | ambient : RootHistory io memory wait poll startup first (before, state) →
      ResourceAdvance [] before after → RootHistory io memory wait poll startup first (after, state)

theorem RootHistory.preserves (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat)
    (wait : IO (Except Error RootEffects.Observation))
    (poll startup : IO (Except IO.Error (Option RootEffects.Observation)))
    (waitRefines : ∀ before after observation, io.execute wait before (.ok observation) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (pollRefines : ∀ before after observation, io.execute poll before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (startupRefines : ∀ before after observation, io.execute startup before (.ok (some observation)) after →
      observation.pid = pid ∧ after.kernel.rootReaped identity = true)
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootKnowledgeInvariant pid identity before.1 before.2)
    (history : RootHistory io memory wait poll startup before after) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  induction history with
  | initial => exact initial
  | wait previous ran ih => exact (root_cache_refines_knowledge io memory pid identity wait waitRefines _ _ _ ih ran).1
  | poll previous ran ih => exact (root_poll_cache_refines_knowledge io memory pid identity poll pollRefines _ _ _ ih ran).1
  | startup previous ran ih => exact (root_poll_cache_refines_knowledge io memory pid identity startup startupRefines _ _ _ ih ran).1
  | ambient previous frame ih =>
    intro observation same
    obtain ⟨pidEq, reaped⟩ := ih observation same
    exact ⟨pidEq, frame.kernel.reaped _ reaped⟩

/-- Reaping outside a cache producer is excluded while that cache is empty. -/
inductive RootHistory.ReapExclusive {io : MonadSemantics IO ResourceState}
    {memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io}
    {wait : IO (Except Error RootEffects.Observation)}
    {poll startup : IO (Except IO.Error (Option RootEffects.Observation))} (identity : Nat) :
    {first last : ResourceState × Option RootEffects.Observation} →
      RootHistory io memory wait poll startup first last → Prop where
  | initial : ReapExclusive identity (.initial (state := state))
  | wait : ReapExclusive identity history → ReapExclusive identity (.wait history execution)
  | poll : ReapExclusive identity history → ReapExclusive identity (.poll history execution)
  | startup : ReapExclusive identity history → ReapExclusive identity (.startup history execution)
  | ambient {before after : ResourceState} {cached : Option RootEffects.Observation}
      {history : RootHistory io memory wait poll startup first (before, cached)} :
      ReapExclusive identity history → (frame : ResourceAdvance [] before after) →
      (cached = none → after.kernel.rootReaped identity = before.kernel.rootReaped identity) →
      ReapExclusive identity (.ambient history frame)

theorem RootHistory.preserves_authority (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (pid : UInt32) (identity : Nat)
    (wait : IO (Except Error RootEffects.Observation))
    (poll startup : IO (Except IO.Error (Option RootEffects.Observation)))
    (waitRefines : ∀ before after result, RootCacheInvariant pid identity before none →
      io.execute wait before result after → match result with
        | .error _ => RootCacheInvariant pid identity after none
        | .ok observation => RootCacheInvariant pid identity after (some observation))
    (pollRefines : ∀ before after result, RootCacheInvariant pid identity before none →
      io.execute poll before result after → match result with
        | .error _ | .ok none => RootCacheInvariant pid identity after none
        | .ok (some observation) => RootCacheInvariant pid identity after (some observation))
    (startupRefines : ∀ before after result, RootCacheInvariant pid identity before none →
      io.execute startup before result after → match result with
        | .error _ | .ok none => RootCacheInvariant pid identity after none
        | .ok (some observation) => RootCacheInvariant pid identity after (some observation))
    (before after : ResourceState × Option RootEffects.Observation)
    (initial : RootCacheInvariant pid identity before.1 before.2)
    (history : RootHistory io memory wait poll startup before after)
    (exclusive : history.ReapExclusive identity) : RootCacheInvariant pid identity after.1 after.2 := by
  induction exclusive with
  | initial => exact initial
  | wait prior ih => exact (root_cache_refines_reaping io memory pid identity wait
      (fun first last result initial ran => by cases result <;> exact waitRefines first last _ initial ran) _ _ _ ih ‹_›).1
  | poll prior ih => exact (root_poll_cache_refines_reaping io memory pid identity poll
      (fun first last result initial ran => by cases result with
        | error error => exact pollRefines first last _ initial ran
        | ok value => cases value <;> exact pollRefines first last _ initial ran) _ _ _ ih ‹_›).1
  | startup prior ih => exact (root_poll_cache_refines_reaping io memory pid identity startup
      (fun first last result initial ran => by cases result with
        | error error => exact startupRefines first last _ initial ran
        | ok value => cases value <;> exact startupRefines first last _ initial ran) _ _ _ ih ‹_›).1
  | @ambient first last cached previous exclusive frame unreaped ih =>
    cases cached with
    | none =>
      have live := (unreaped rfl).trans ih.2
      exact ⟨frame.kernel.unreapedPid pid identity ih.1 ih.2 live, live⟩
    | some observation => exact ⟨ih.1, frame.kernel.reaped identity ih.2⟩

/-- The local positive-PID signal is selected only while that PID names the unreaped owned root. -/
theorem local_signal_refines_identity (pid actual : UInt32) (identity : Nat)
    (world : ResourceState) (cached : Option RootEffects.Observation)
    (trace : List (Event RootEffects.Operation))
    (owned : RootCacheInvariant pid identity world cached)
    (invocation : Invokes (RootEffects.signalLocal cached pid) trace (.kill actual)) :
    world.kernel.currentPid actual = some identity ∧ world.kernel.rootReaped identity = false := by
  obtain ⟨empty, same, _⟩ := RootEffects.local_signal_requires_no_reap_receipt cached pid actual trace invocation
  subst cached
  subst actual
  exact owned

/--
Individual read/write syscalls and callback frame contracts. The callbacks may
fail or diverge; they must not close/replace the owned log or consume the source
pipe outside the pump. No field assumes that a pump drains or completes.
-/
structure PumpBoundary (names : ResourceNames) (semantics : MonadSemantics IO ResourceState)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit) : Prop where
  read : ∀ {source log before after result},
    semantics.execute (handleReadSome source (UInt32.ofNat pumpChunkBytes)) before result after →
      PumpReadNativeStep names log before (.read source) result after
  write : ∀ {owned log bytes before after result},
    semantics.execute (writeAll log bytes) before result after →
      ResourceAdvance [owned] before after
  sinkFrame : ∀ {log bytes before after result},
    semantics.execute (PumpEffects.invokeRead sink endAction (.sink bytes)) before result after →
      ResourceAdvance [log] before after
  endFrame : ∀ {log before after result},
    semantics.execute (PumpEffects.invokeRead sink endAction .endCallback) before result after →
      ResourceAdvance [log] before after
  sync : ∀ {log before after result},
    semantics.execute (fsync log) before result after → PumpNativeStep names before (.sync log) result after
  close : ∀ {log before after result},
    semantics.execute (ProcessGuard.Posix.close log) before result after → PumpNativeStep names before (.close log) result after
  containFrame : ∀ {before after result},
    semantics.execute (PumpEffects.invoke sink endAction contain .contain) before result after →
      ResourceAdvance [] before after

theorem pump_read_invoke_refines (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (boundary : PumpBoundary names semantics sink endAction contain)
    (log : Fd) {α} (operation : PumpEffects.ReadOperation α)
    (before after : ResourceState) (result : α)
    (execution : semantics.execute (PumpEffects.invokeRead sink endAction operation) before result after) :
    PumpReadNativeStep names log before operation result after := by
  cases operation with
  | read source => exact boundary.read execution
  | write actual bytes => exact ⟨boundary.write execution, trivial⟩
  | sink bytes => exact ⟨boundary.sinkFrame execution, trivial⟩
  | endCallback => exact ⟨boundary.endFrame execution, trivial⟩

theorem pump_invoke_refines (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary semantics)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (boundary : PumpBoundary names semantics sink endAction contain)
    {α} (operation : PumpEffects.Operation α) (before after : ResourceState) (result : α)
    (execution : semantics.execute (PumpEffects.invoke sink endAction contain operation)
      before result after) : PumpNativeStep names before operation result after := by
  cases operation with
  | body stream source log hasSink hasEnd =>
      exact Machine.interpret_refines semantics runtime (PumpReadNativeStep names log)
        (PumpEffects.machine stream source log hasSink hasEnd) (PumpEffects.invokeRead sink endAction)
        (fun {_} {_} {_} {_} {_} executed =>
          pump_read_invoke_refines names semantics sink endAction contain boundary log _ _ _ _ executed)
        0 before after result execution
  | sync log => exact boundary.sync execution
  | close log => exact boundary.close execution
  | contain => exact boundary.containFrame execution

/-- A successful worker execution drains its own pipe and settles its original log lease. -/
theorem runPump_io_refines_retirement (names : ResourceNames)
    (semantics : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary semantics)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (boundary : PumpBoundary names semantics sink endAction contain)
    (lease : Nat) (before after : ResourceState) (result : PumpEffects.Success stream)
    (owned : before.descriptors log = some lease)
    (execution : semantics.execute (runPump child stream log sink endAction contain)
      before (.ok result) after) :
    result.rootPid = child.pid ∧ result.log = log ∧
      after.eof (names.handle (PumpEffects.source child stream)) = true ∧
      after.synced lease = true ∧ after.retired lease = true := by
  obtain ⟨middle, checked, pumped, returned⟩ := semantics.bind_inv execution
  rcases checked with ⟨outcome, certificate⟩
  cases outcome with
  | error error => cases (semantics.pure_inv returned).1
  | ok count =>
      obtain ⟨equal, states⟩ := semantics.pure_inv returned
      cases equal
      cases states
      obtain ⟨trace, followed, observed⟩ := Program.interpret_refines semantics (PumpNativeStep names)
        (PumpEffects.invoke sink endAction contain)
        (fun {_} {_} {_} {_} {_} executed =>
          pump_invoke_refines names semantics runtime sink endAction contain boundary _ _ _ _ executed)
        _ before _ _ pumped
      exact ⟨rfl, rfl, pump_refines_retirement names stream (PumpEffects.source child stream)
        log lease sink.isSome endAction.isSome count before _ trace owned followed observed⟩

theorem startWorker_io_has_origin
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (tasks : TaskEffects.Boundary base io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (before after : world) (worker : PumpEffects.Worker stream)
    (execution : base.execute (PumpEffects.startWorker child stream log sink endAction contain)
      before worker after) :
    worker.rootPid = child.pid ∧ worker.log = log ∧
      tasks.origin worker.task (runPump child stream log sink endAction contain) before := by
  obtain ⟨middle, checked, started, returned⟩ := base.bind_inv execution
  obtain ⟨value, state⟩ := base.pure_inv returned
  cases value
  cases state
  exact ⟨rfl, rfl, TaskEffects.start_io_has_origin base io tasks _ before _ checked started⟩

/-- Joining the actual worker exposes the execution that produced its returned success. -/
theorem waitWorker_io_has_history
    (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (stream : OutputStream) (worker : PumpEffects.Worker stream)
    (action : IO (Except Error (PumpEffects.Success stream)))
    (initial before after : world) (delivered : PumpEffects.Delivered stream)
    (origin : tasks.origin worker.task action initial)
    (execution : io.execute (PumpEffects.waitWorker worker) before (.ok delivered) after) :
    delivered.rootPid = worker.rootPid ∧ delivered.log = worker.log ∧
      ∃ workerBefore workerAfter, tasks.begins worker.task action initial workerBefore ∧
        tasks.finishes worker.task workerAfter after ∧
        io.execute action workerBefore (.ok delivered.toSuccess) workerAfter := by
  obtain ⟨middle, checked, waited, continued⟩ := io.bind_inv execution
  have nativeWait := lifted.lift_inv waited
  rcases checked with ⟨result, certificate⟩
  cases result with
  | error error => cases (io.pure_inv continued).1
  | ok result =>
      cases result with
      | error error => cases (io.pure_inv continued).1
      | ok success =>
          dsimp only at continued
          split at continued
          · rename_i sameRoot
            split at continued
            · rename_i sameLog
              obtain ⟨returned, state⟩ := io.pure_inv continued
              cases returned
              cases state
              exact ⟨sameRoot.symm, sameLog.symm,
                TaskEffects.join_io_has_history base io tasks action worker.task initial before _
                  (.ok success) ⟨.ok (.ok success), certificate⟩ origin rfl nativeWait⟩
            · cases (io.pure_inv continued).1
          · cases (io.pure_inv continued).1

/--
Successful joining preserves the worker's physical retirement facts. Ownership
transfer and scheduler frames concern only retained objects and lifetime facts;
the pump's EOF, sync, and close properties are derived from its actual execution.
-/
theorem waitWorker_io_refines_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (boundary : PumpBoundary names io sink endAction contain)
    (lease : Nat) (worker : PumpEffects.Worker stream)
    (initial before after : ResourceState) (delivered : PumpEffects.Delivered stream)
    (origin : tasks.origin worker.task (runPump child stream log sink endAction contain) initial)
    (transferred : ∀ workerBefore,
      tasks.begins worker.task (runPump child stream log sink endAction contain) initial workerBefore →
        workerBefore.descriptors log = some lease)
    (joinedFrame : ∀ workerAfter, tasks.finishes worker.task workerAfter after →
      ResourceAdvance [] workerAfter after)
    (execution : io.execute (PumpEffects.waitWorker worker) before (.ok delivered) after) :
    delivered.rootPid = child.pid ∧ delivered.log = log ∧
      after.eof (names.handle (PumpEffects.source child stream)) = true ∧
      after.synced lease = true ∧ after.retired lease = true := by
  obtain ⟨_, _, workerBefore, workerAfter, started, finished, ran⟩ :=
    waitWorker_io_has_history base io lifted tasks stream worker _ initial before after delivered origin execution
  obtain ⟨root, sameLog, eof, synced, retired⟩ := runPump_io_refines_retirement names io runtime child stream
    log sink endAction contain boundary lease workerBefore workerAfter delivered.toSuccess
      (transferred workerBefore started) ran
  have frame := joinedFrame workerAfter finished
  exact ⟨root, sameLog, frame.eof _ eof, frame.synced _ synced, frame.retired _ retired⟩

/-- Waiting may schedule workers but cannot undo facts about completed object lifetimes. -/
structure TaskFrameBoundary (base : MonadSemantics BaseIO ResourceState) : Prop where
  wait : ∀ {α : Type} {task : Task (Except IO.Error α)} {before after result},
    base.execute (IO.wait task) before result after → ResourceAdvance [] before after

structure PollingFrameBoundary (base : MonadSemantics BaseIO ResourceState) : Prop where
  finished : ∀ {α : Type} {task : Task α} {before after result},
    base.execute (IO.hasFinished task) before result after → ResourceAdvance [] before after
  clock : ∀ {before after result},
    base.execute IO.monoNanosNow before result after → ResourceAdvance [] before after
  sleep : ∀ {milliseconds before after result},
    base.execute (IO.sleep milliseconds) before result after → ResourceAdvance [] before after

structure RefFrames (cell : Type) (io : MonadSemantics IO ResourceState) : Prop where
  get : ∀ {reference : IO.Ref cell} {before after result},
    io.execute reference.get before result after → ResourceAdvance [] before after
  set : ∀ {reference : IO.Ref cell} {value before after result},
    io.execute (reference.set value) before result after → ResourceAdvance [] before after

theorem resource_observations_frame {Op : Type → Type} {before after : ResourceState}
    {trace : List (Event Op)}
    (observed : Observes (fun before _ _ after => ResourceAdvance [] before after) before trace after) :
    ResourceAdvance [] before after := by
  induction observed with
  | nil => exact ResourceAdvance.refl [] _
  | cons frame rest ih => exact frame.trans [] _ _ _ ih

theorem poll_io_frame (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io) (child : IO.Process.Child config)
    (before after : ResourceState) (result : Except IO.Error (Option RootEffects.Observation))
    (execution : io.execute (RootEffects.pollChecked child) before result after) : ResourceAdvance [] before after := by
  obtain ⟨polledAt, checked, polled, returned⟩ := io.bind_inv execution
  have same : after = polledAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases same
  obtain ⟨_, _, observed⟩ := Program.interpret_refines io
    (fun before _ _ after => ResourceAdvance [] before after) RootEffects.invoke
    (fun {α} {operation} {before} {after} {result} ran => by
      have observed := native.native ran
      cases operation with
      | wait child => exact observed.1
      | poll child => exact observed.1
      | kill pid => exact observed)
    (RootEffects.pollProgram child) before after checked polled
  exact resource_observations_frame observed

theorem waitWorker_frame
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (frames : TaskFrameBoundary base)
    (worker : PumpEffects.Worker stream) (before after : ResourceState)
    (result : Except Error (PumpEffects.Delivered stream))
    (execution : io.execute (PumpEffects.waitWorker worker) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨joinedAt, checked, waited, continued⟩ := io.bind_inv execution
  have frame := frames.wait (TaskEffects.join_io_native base worker.task before joinedAt checked
    (lifted.lift_inv waited))
  rcases checked with ⟨result, certificate⟩
  cases result with
  | error error => exact (io.pure_inv continued).2 ▸ frame
  | ok result =>
    cases result with
    | error error => exact (io.pure_inv continued).2 ▸ frame
    | ok success =>
      dsimp only at continued
      split at continued
      · split at continued
        · exact (io.pure_inv continued).2 ▸ frame
        · exact (io.pure_inv continued).2 ▸ frame
      · exact (io.pure_inv continued).2 ▸ frame

theorem waitWorker_success_frame
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (frames : TaskFrameBoundary base)
    (worker : PumpEffects.Worker stream) (before after : ResourceState)
    (delivered : PumpEffects.Delivered stream)
    (execution : io.execute (PumpEffects.waitWorker worker) before (.ok delivered) after) :
    ResourceAdvance [] before after := by
  obtain ⟨joinedAt, checked, waited, continued⟩ := io.bind_inv execution
  have frame := frames.wait (TaskEffects.join_io_native base worker.task before joinedAt checked
    (lifted.lift_inv waited))
  rcases checked with ⟨result, certificate⟩
  cases result with
  | error error => cases (io.pure_inv continued).1
  | ok result =>
    cases result with
    | error error => cases (io.pure_inv continued).1
    | ok success =>
      dsimp only at continued
      split at continued
      · split at continued
        · obtain ⟨_, same⟩ := io.pure_inv continued
          exact same ▸ frame
        · cases (io.pure_inv continued).1
      · cases (io.pure_inv continued).1

end Process.Settlement
