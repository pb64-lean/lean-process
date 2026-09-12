module

public import Process.CompletionSource
public import Process.Readiness
import all Process.CompletionSource
import all Process.Managed
import all ProcessGuard.Posix

public section

namespace Process.LaunchResources

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource ProcessGuard.Posix

structure NativeBoundary (io : MonadSemantics IO ResourceState) : Prop where
  opened : ∀ path flags mode before after descriptor,
    io.execute (Native.openRaw path flags mode) before (.ok descriptor) after →
    ∃ lease, after.descriptors descriptor = some lease ∧ after.retired lease = false
  openedAt : ∀ directory name flags mode before after descriptor,
    io.execute (Native.openAtRaw directory name flags mode) before (.ok descriptor) after →
    (∀ lease, before.descriptors descriptor = some lease → before.retired lease = true) ∧
    ∃ lease, after.descriptors descriptor = some lease ∧ after.retired lease = false
  stat : ∀ owned descriptor before after result,
    io.execute (Native.fstatRaw descriptor) before result after → ResourceAdvance owned before after
  owner : ∀ owned before after result,
    io.execute Native.geteuidRaw before result after → ResourceAdvance owned before after
  chmod : ∀ owned descriptor mode before after result,
    io.execute (Native.fchmodRaw descriptor mode) before result after → ResourceAdvance owned before after
  close : ∀ owned descriptor before after result, descriptor ∉ owned →
    io.execute (Native.closeRaw descriptor) before result after → ResourceAdvance owned before after

def LiveOwned (owned : List Fd) (world : ResourceState) : Prop :=
  ∀ descriptor, descriptor ∈ owned → ∃ lease,
    world.descriptors descriptor = some lease ∧ world.retired lease = false

theorem LiveOwned.advance (owned : List Fd) (before after : ResourceState)
    (initial : LiveOwned owned before) (frame : ResourceAdvance owned before after) : LiveOwned owned after := by
  intro descriptor member
  obtain ⟨lease, bound, active⟩ := initial descriptor member
  exact ⟨lease, (frame.descriptors descriptor member).trans bound,
    frame.active descriptor lease member bound active⟩

structure AllocationFrames (io : MonadSemantics IO ResourceState) : Prop where
  opened : ∀ owned path flags mode before after result, LiveOwned owned before →
    io.execute (Native.openRaw path flags mode) before result after → ResourceAdvance owned before after
  openedAt : ∀ owned directory name flags mode before after result, LiveOwned owned before →
    io.execute (Native.openAtRaw directory name flags mode) before result after → ResourceAdvance owned before after
  fresh : ∀ path flags mode before after descriptor,
    io.execute (Native.openRaw path flags mode) before (.ok descriptor) after →
    ∀ lease, before.descriptors descriptor = some lease → before.retired lease = true

structure RandomBoundary (io : MonadSemantics IO ResourceState) (owned : List Fd) : Prop where
  random : ∀ count before after result,
    io.execute (Native.randomBytesRaw count) before result after → ResourceAdvance owned before after

structure PreparationBoundary (io : MonadSemantics IO ResourceState) (owned : List Fd) : Prop where
  environment : ∀ {before after result},
    io.execute Std.Internal.UV.System.osEnviron before result after → ResourceAdvance owned before after
  mutex : ∀ {cell : Type} {initial : cell} {mutex : Std.Mutex cell} {before after},
    io.execute (liftM (Std.Mutex.new initial)) before mutex after → ResourceAdvance owned before after
  reference : ∀ {cell : Type} {initial : cell} {reference : IO.Ref cell} {before after},
    io.execute (IO.mkRef initial) before reference after → ResourceAdvance owned before after
  spawn : ∀ {arguments : IO.Process.SpawnArgs} {child : IO.Process.Child arguments.toStdioConfig} {before after},
    io.execute (IO.Process.spawn arguments) before child after → ResourceAdvance owned before after

structure SpawnIdentityBoundary (names : ResourceNames) (io : MonadSemantics IO ResourceState) : Prop where
  spawned : ∀ {arguments : IO.Process.SpawnArgs} {child : IO.Process.Child arguments.toStdioConfig} {before after},
    io.execute (IO.Process.spawn arguments) before child after →
      after.kernel.currentPid child.pid = some (names.child child) ∧
        after.kernel.rootReaped (names.child child) = false

structure RootAllocationFrames (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (root : Std.Mutex (Option RootEffects.Observation)) : Prop where
  mutex : ∀ {cell : Type} {initial : cell} {mutex : Std.Mutex cell} {before after} {cached},
    io.execute (liftM (Std.Mutex.new initial)) before mutex after →
      memory.contents root before cached → memory.contents root after cached
  spawn : ∀ {arguments : IO.Process.SpawnArgs} {child : IO.Process.Child arguments.toStdioConfig} {before after} {cached},
    io.execute (IO.Process.spawn arguments) before child after →
      memory.contents root before cached → memory.contents root after cached

structure RootBirthFrame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (root : Std.Mutex (Option RootEffects.Observation)) (identity : Nat) (before after : ResourceState) : Prop where
  resources : ResourceAdvance [] before after
  unreaped : after.kernel.rootReaped identity = before.kernel.rootReaped identity
  contents : ∀ cached, memory.contents root before cached → memory.contents root after cached

theorem RootBirthFrame.trans (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (root : Std.Mutex (Option RootEffects.Observation)) (identity : Nat) (before middle after : ResourceState)
    (first : RootBirthFrame io memory root identity before middle)
    (last : RootBirthFrame io memory root identity middle after) : RootBirthFrame io memory root identity before after :=
  ⟨first.resources.trans [] _ _ _ last.resources, last.unreaped.trans first.unreaped,
    fun cached value => last.contents cached (first.contents cached value)⟩

structure RootPublicationBoundary (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (root : Std.Mutex (Option RootEffects.Observation)) (identity : Nat) : Prop where
  reference : ∀ {cell : Type} {value : cell} {reference : IO.Ref cell} {before after},
    io.execute (reference.set value) before () after → RootBirthFrame io roots root identity before after
  enter : ∀ cell mutex before after, (memory cell).enter mutex before after → RootBirthFrame io roots root identity before after
  leave : ∀ cell mutex before after, (memory cell).leave mutex before after → RootBirthFrame io roots root identity before after

theorem mutex_set_preserves_root (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (root : Std.Mutex (Option RootEffects.Observation)) (identity : Nat)
    (native : RootPublicationBoundary io memory roots root identity)
    {cell : Type} (mutex : Std.Mutex cell) (value : cell) (before after : ResourceState)
    (execution : io.execute (mutex.atomically (set value)) before () after) : RootBirthFrame io roots root identity before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, written⟩ := (memory cell).lock_inv execution
  have same := congrArg Prod.fst ((memory cell).set_inv written)
  dsimp only at same
  subst last
  exact (native.enter cell mutex before first entered).trans io roots root identity _ _ _ (native.leave cell mutex first after left)
structure PublicationBoundary (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io) (owned : List Fd) : Prop where
  reference : ∀ {cell : Type} {value : cell} {reference : IO.Ref cell} {before after},
    io.execute (reference.set value) before () after → ResourceAdvance owned before after
  enter : ∀ cell mutex before after, (memory cell).enter mutex before after → ResourceAdvance owned before after
  leave : ∀ cell mutex before after, (memory cell).leave mutex before after → ResourceAdvance owned before after

theorem mutex_set_frame (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io) (owned : List Fd)
    (native : PublicationBoundary io memory owned) {cell : Type} (mutex : Std.Mutex cell)
    (value : cell) (before after : ResourceState)
    (execution : io.execute (mutex.atomically (set value)) before () after) : ResourceAdvance owned before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, written⟩ := (memory cell).lock_inv execution
  have stored := (memory cell).set_inv written
  have worldEq := congrArg Prod.fst stored
  dsimp only at worldEq
  subst last
  exact (native.enter cell mutex before first entered).trans owned _ _ _ (native.leave cell mutex first after left)

theorem allocated_cells_frame (io : MonadSemantics IO ResourceState) (owned : List Fd)
    (native : PreparationBoundary io owned) (owner : LaunchCleanupOwner) (before after : ResourceState)
    (source : owner.AllocatedCells io before after) : ResourceAdvance owned before after := by
  obtain ⟨supervisorAt, targetAt, runtimeAt, stdoutAt, stderrAt, custodyAt, containmentAt, childAt, releaseAt, rootAt,
    supervisor, target, runtime, stdout, stderr, custody, containment, child, release, root, completion⟩ := source
  have frame := native.mutex supervisor
  have frame := frame.trans owned _ _ _ (native.mutex target)
  have frame := frame.trans owned _ _ _ (native.mutex runtime)
  have frame := frame.trans owned _ _ _ (native.reference stdout)
  have frame := frame.trans owned _ _ _ (native.reference stderr)
  have frame := frame.trans owned _ _ _ (native.reference custody)
  have frame := frame.trans owned _ _ _ (native.mutex containment)
  have frame := frame.trans owned _ _ _ (native.mutex child)
  have frame := frame.trans owned _ _ _ (native.mutex release)
  have frame := frame.trans owned _ _ _ (native.mutex root)
  exact frame.trans owned _ _ _ (native.mutex completion)

theorem random_read_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (owned : List Fd) (native : RandomBoundary io owned) (count : Nat) (accumulator : ByteArray)
    (before after : ResourceState) (result : SysResult ByteArray)
    (execution : io.execute (RandomEffects.read count accumulator) before result after) : ResourceAdvance owned before after := by
  obtain ⟨returnedAt, checked, read, returned⟩ := io.bind_inv execution
  obtain ⟨_, unchanged⟩ := io.pure_inv returned
  cases unchanged
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => ResourceAdvance owned before after)
    RandomEffects.machine RandomEffects.invoke (by
      intro value operation before after result execution
      cases operation with
      | random count => exact native.random count before after result execution)
    (count, accumulator) before after checked read
  have historyFrame : ∀ {first last : ResourceState} {trace : List (Event RandomEffects.Operation)},
      Observes (fun before _ _ after => ResourceAdvance owned before after) first trace last → ResourceAdvance owned first last := by
    intro first last trace history
    induction history with
    | nil => exact ResourceAdvance.refl owned _
    | cons frame _ ih => exact frame.trans owned _ _ _ ih
  exact historyFrame observed

theorem secure_random_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (owned : List Fd) (native : RandomBoundary io owned) (count : UInt32)
    (before after : ResourceState) (result : SysResult ByteArray)
    (execution : io.execute (secureRandomBytes count) before result after) : ResourceAdvance owned before after := by
  unfold secureRandomBytes at execution
  split at execution
  · obtain ⟨_, unchanged⟩ := io.pure_inv execution
    exact unchanged ▸ ResourceAdvance.refl owned before
  · exact random_read_frame io runtime owned native count.toNat ByteArray.empty before after result execution

theorem fresh_ready_name_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (owned : List Fd) (native : RandomBoundary io owned) (before after : ResourceState) (name : String)
    (execution : ReadyNameEffects.Generated io before name after) : ResourceAdvance owned before after := by
  obtain ⟨sampledAt, sampled, sampledRan, returned⟩ := io.bind_inv execution
  have frame := secure_random_frame io runtime owned native 16 before sampledAt sampled sampledRan
  cases sampled with
  | error error => cases (io.pure_inv returned).1
  | ok bytes =>
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    exact unchanged ▸ frame

private theorem stat_frame (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (owned : List Fd) (descriptor : Fd) (before after : ResourceState) (result : SysResult StatSnapshot)
    (execution : io.execute (fstat descriptor) before result after) : ResourceAdvance owned before after := by
  obtain ⟨sampledAt, sampled, sampledRan, returned⟩ := io.bind_inv execution
  cases sampled with
  | error error =>
    obtain ⟨_, same⟩ := io.pure_inv returned
    cases same
    exact native.stat owned descriptor before after _ sampledRan
  | ok values =>
    obtain ⟨_, same⟩ := io.pure_inv returned
    cases same
    exact native.stat owned descriptor before after _ sampledRan

theorem input_open_preserves_owned (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (allocation : AllocationFrames io) (owned : List Fd) (directory : Fd) (name : String) (maximum : UInt64)
    (before after : ResourceState)
    (checked : {result : SysResult (Fd × UInt64) // ∃ trace, Executes (PrivateInputEffects.program directory name maximum) trace result})
    (initial : LiveOwned owned before)
    (execution : io.execute (PrivateInputEffects.openChecked directory name maximum) before checked after) :
    ResourceAdvance owned before after := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (PrivateInputEffects.invoke operation) before result after)
    PrivateInputEffects.invoke (fun ran => ran) (PrivateInputEffects.program directory name maximum) before after checked execution
  generalize resultEq : checked.val = result at followed
  unfold PrivateInputEffects.program at followed
  split at followed
  · cases followed
    cases observed
    exact ResourceAdvance.refl owned before
  · cases followed with
    | call remaining =>
      rename_i tail opened
      cases observed with
      | cons opening observed =>
        rename_i openedAt
        have openingFrame := allocation.openedAt owned directory name _ _ before openedAt opened initial opening
        cases opened with
        | error error =>
          cases remaining
          cases observed
          exact openingFrame
        | ok descriptor =>
          have separate : descriptor ∉ owned := by
            intro member
            obtain ⟨lease, bound, active⟩ := initial descriptor member
            have retired := (native.openedAt directory name _ _ before openedAt descriptor opening).1 lease bound
            rw [active] at retired
            cases retired
          apply openingFrame.trans owned _ _ _
          apply Program.observed_frames (ResourceAdvance owned) (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
            (fun before operation result after => io.execute (PrivateInputEffects.invoke operation) before result after) _ ?_ remaining observed
          refine ⟨fun first last result ran => stat_frame io native owned descriptor first last result ran, ?_⟩
          intro stated
          cases stated with
          | error error =>
            exact ⟨fun first last result ran => native.close owned descriptor first last result separate ran, fun _ => trivial⟩
          | ok stat =>
            refine ⟨fun first last result ran => native.owner owned first last result ran, ?_⟩
            intro owner
            dsimp only
            split
            · trivial
            · exact ⟨fun first last result ran => native.close owned descriptor first last result separate ran, fun _ => trivial⟩

structure ReadFrames (io : MonadSemantics IO ResourceState) (owned : List Fd) : Prop where
  read : ∀ descriptor maximum before after result,
    io.execute (Native.readRaw descriptor maximum) before result after → ResourceAdvance owned before after

theorem read_frame (io : MonadSemantics IO ResourceState) (owned : List Fd)
    (native : ReadFrames io owned) (descriptor : Fd) (maximum : UInt32)
    (before after : ResourceState) (result : SysResult ByteArray)
    (execution : io.execute (ProcessGuard.Posix.read descriptor maximum) before result after) : ResourceAdvance owned before after := by
  unfold ProcessGuard.Posix.read at execution
  split at execution
  · obtain ⟨_, unchanged⟩ := io.pure_inv execution
    exact unchanged ▸ ResourceAdvance.refl owned before
  · exact native.read descriptor maximum before after result execution

theorem ready_read_preserves_owned (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (owned : List Fd) (native : ReadFrames io owned) (descriptor : Fd) (before after : ResourceState)
    (checked : {result : Except Error ByteArray // ∃ trace, (ReadyEffects.readMachine descriptor).Executes ByteArray.empty trace result})
    (execution : io.execute (ReadyEffects.readChecked descriptor) before checked after) : ResourceAdvance owned before after := by
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => ResourceAdvance owned before after) (ReadyEffects.readMachine descriptor)
    ReadyEffects.invokeRead (by
      intro value operation before after result ran
      cases operation with
      | read descriptor count => exact read_frame io owned native descriptor count before after result ran)
    ByteArray.empty before after checked execution
  have historyFrame : ∀ {first last : ResourceState} {trace : List (Event ReadyEffects.ReadOperation)},
      Observes (fun before _ _ after => ResourceAdvance owned before after) first trace last → ResourceAdvance owned first last := by
    intro first last trace history
    induction history with
    | nil => exact ResourceAdvance.refl owned _
    | cons frame _ ih => exact frame.trans owned _ _ _ ih
  exact historyFrame observed

private theorem private_directory_validation_frame (io : MonadSemantics IO ResourceState)
    (native : NativeBoundary io) (owned : List Fd) (descriptor : Fd)
    (before after : ResourceState) (result : SysResult FileIdentity)
    (execution : io.execute (validatePrivateDirectoryDescriptor descriptor) before result after) : ResourceAdvance owned before after := by
  obtain ⟨statedAt, stated, statedRan, continued⟩ := io.bind_inv execution
  have frame := stat_frame io native owned descriptor before statedAt stated statedRan
  cases stated with
  | error error =>
    obtain ⟨_, same⟩ := io.pure_inv continued
    exact same ▸ frame
  | ok stat =>
    obtain ⟨ownedAt, owner, ownedRan, returned⟩ := io.bind_inv continued
    have frame := frame.trans owned _ _ _ (native.owner owned statedAt ownedAt owner ownedRan)
    split at returned <;>
      obtain ⟨_, same⟩ := io.pure_inv returned <;>
      exact same ▸ frame

theorem directory_open_creates_lease (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (path : String) (before after : ResourceState) (descriptor : Fd)
    (execution : io.execute (openPrivateDirectory path) before (.ok descriptor) after) :
    ∃ lease, after.descriptors descriptor = some lease ∧ after.retired lease = false := by
  obtain ⟨validatedAt, validated, validatedRan, returned⟩ := io.bind_inv execution
  cases validated with
  | error error => cases (io.pure_inv returned).1
  | ok pair =>
    rcases pair with ⟨actual, identity⟩
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    cases unchanged
    obtain ⟨openedAt, opened, openedRan, continued⟩ := io.bind_inv validatedRan
    cases opened with
    | error error => cases (io.pure_inv continued).1
    | ok opened =>
      obtain ⟨checkedAt, checked, checkedRan, returned⟩ := io.bind_inv continued
      cases checked with
      | error error =>
        obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
        cases (io.pure_inv returned).1
      | ok identity =>
        obtain ⟨same, unchanged⟩ := io.pure_inv returned
        cases same
        cases unchanged
        unfold openPath at openedRan
        split at openedRan
        · cases (io.pure_inv openedRan).1
        · obtain ⟨lease, bound, active⟩ := native.opened _ _ _ before openedAt descriptor openedRan
          have frame := private_directory_validation_frame io native [descriptor] descriptor openedAt after _ checkedRan
          exact ⟨lease, (frame.descriptors descriptor (by simp)).trans bound,
            frame.active descriptor lease (by simp) bound active⟩

theorem directory_open_preserves_owned (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (allocation : AllocationFrames io) (owned : List Fd) (path : String)
    (before after : ResourceState) (descriptor : Fd) (initial : LiveOwned owned before)
    (execution : io.execute (openPrivateDirectory path) before (.ok descriptor) after) :
    ResourceAdvance owned before after ∧ descriptor ∉ owned := by
  obtain ⟨validatedAt, validated, validatedRan, returned⟩ := io.bind_inv execution
  cases validated with
  | error error => cases (io.pure_inv returned).1
  | ok pair =>
    rcases pair with ⟨actual, identity⟩
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    cases unchanged
    obtain ⟨openedAt, opened, openedRan, continued⟩ := io.bind_inv validatedRan
    cases opened with
    | error error => cases (io.pure_inv continued).1
    | ok opened =>
      obtain ⟨checkedAt, checked, checkedRan, returned⟩ := io.bind_inv continued
      cases checked with
      | error error =>
        obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
        cases (io.pure_inv returned).1
      | ok identity =>
        obtain ⟨same, unchanged⟩ := io.pure_inv returned
        cases same
        cases unchanged
        unfold openPath at openedRan
        split at openedRan
        · cases (io.pure_inv openedRan).1
        · have openedFrame := allocation.opened owned _ _ _ before openedAt _ initial openedRan
          have checkedFrame := private_directory_validation_frame io native owned descriptor openedAt after _ checkedRan
          refine ⟨openedFrame.trans owned _ _ _ checkedFrame, ?_⟩
          intro member
          obtain ⟨lease, bound, active⟩ := initial descriptor member
          have retired := allocation.fresh _ _ _ before openedAt descriptor openedRan lease bound
          rw [active] at retired
          cases retired

private theorem chmod_frame (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (owned : List Fd) (descriptor : Fd) (before after : ResourceState) (result : SysResult Unit)
    (execution : io.execute (fchmod600 descriptor) before result after) : ResourceAdvance owned before after := by
  unfold fchmod600 at execution
  split at execution
  · obtain ⟨_, same⟩ := io.pure_inv execution
    exact same ▸ ResourceAdvance.refl owned before
  · exact native.chmod owned descriptor _ before after result execution

private theorem close_frame (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (owned : List Fd) (descriptor : Fd) (before after : ResourceState) (result : SysResult Unit)
    (unowned : descriptor ∉ owned) (execution : io.execute (close descriptor) before result after) :
    ResourceAdvance owned before after := by
  unfold close at execution
  split at execution
  · obtain ⟨_, same⟩ := io.pure_inv execution
    exact same ▸ ResourceAdvance.refl owned before
  · exact native.close owned descriptor before after result unowned execution

theorem ready_positive_preserves_owned (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : NativeBoundary io) (allocation : AllocationFrames io) (owned : List Fd) (reads : ReadFrames io owned)
    (directory : Fd) (name : String) (pid : UInt32) (before after : ResourceState)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (initial : LiveOwned owned before) (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (positive : checked.val = .ok true) : ResourceAdvance owned before after := by
  obtain ⟨openedAt, readAt, descriptor, size, payload, opened, bytes, openRan, openedEq, readRan, bytesEq, closeRan, parsed⟩ :=
    Readiness.checked_io_provenance io directory name pid before after checked execution positive
  have openFrame := input_open_preserves_owned io native allocation owned directory name _ before openedAt opened initial openRan
  obtain ⟨nativeOpenedAt, statedAt, stat, uid, nativeOpen, _, _, _, _⟩ :=
    Readiness.open_io_provenance io directory descriptor name _ size before openedAt opened openRan openedEq
  have separate : descriptor ∉ owned := by
    intro member
    obtain ⟨lease, bound, active⟩ := initial descriptor member
    have retired := (native.openedAt directory name _ _ before nativeOpenedAt descriptor nativeOpen).1 lease bound
    rw [active] at retired
    cases retired
  have readFrame := ready_read_preserves_owned io runtime owned reads descriptor openedAt readAt bytes readRan
  have closeFrame := close_frame io native owned descriptor readAt after (.ok ()) separate closeRan
  exact openFrame.trans owned _ _ _ (readFrame.trans owned _ _ _ closeFrame)

theorem ready_check_preserves_owned (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : NativeBoundary io) (allocation : AllocationFrames io) (owned : List Fd) (reads : ReadFrames io owned)
    (directory : Fd) (name : String) (pid : UInt32) (before after : ResourceState) (ready : Bool)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (initial : LiveOwned owned before) (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (success : checked.val = .ok ready) : ResourceAdvance owned before after := by
  cases ready with
  | true => exact ready_positive_preserves_owned io runtime native allocation owned reads directory name pid before after checked initial execution success
  | false =>
    obtain ⟨opened, openRan, _⟩ := Readiness.checked_negative_io_provenance io directory name pid before after checked execution success
    exact input_open_preserves_owned io native allocation owned directory name _ before after opened initial openRan

private theorem empty_file_validation_frame (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (owned : List Fd) (descriptor : Fd) (before after : ResourceState) (result : SysResult FileIdentity)
    (execution : io.execute (validatePrivateEmptyFile descriptor) before result after) : ResourceAdvance owned before after := by
  unfold validatePrivateEmptyFile at execution
  split at execution
  · obtain ⟨_, same⟩ := io.pure_inv execution
    exact same ▸ ResourceAdvance.refl owned before
  · obtain ⟨statedAt, stated, statedRan, continued⟩ := io.bind_inv execution
    have frame := stat_frame io native owned descriptor before statedAt stated statedRan
    cases stated with
    | error error =>
      obtain ⟨_, same⟩ := io.pure_inv continued
      exact same ▸ frame
    | ok stat =>
      obtain ⟨ownedAt, owner, ownedRan, returned⟩ := io.bind_inv continued
      have frame := frame.trans owned _ _ _ (native.owner owned statedAt ownedAt owner ownedRan)
      split at returned <;>
        obtain ⟨_, same⟩ := io.pure_inv returned <;>
        exact same ▸ frame

theorem log_open_creates_lease (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (label : String) (path : System.FilePath) (before after : ResourceState) (descriptor : Fd)
    (execution : LogEffects.Opened io label path before descriptor after) :
    ∃ lease, after.descriptors descriptor = some lease ∧ after.retired lease = false := by
  unfold LogEffects.Opened openSecureLog at execution
  split at execution
  · split at execution
    · obtain ⟨directoryAt, directory, directoryRan, continued⟩ := io.bind_inv execution
      cases directory with
      | error error => cases (io.pure_inv continued).1
      | ok directory =>
        obtain ⟨directoryLease, directoryBound, directoryActive⟩ := directory_open_creates_lease io native _ before directoryAt directory directoryRan
        obtain ⟨resultAt, result, resultRan, continued⟩ := io.bind_inv continued
        obtain ⟨closedAt, closed, closedRan, returned⟩ := io.bind_inv continued
        cases result with
        | error error => cases (io.pure_inv returned).1
        | ok result =>
          cases closed with
          | error error =>
            obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
            cases (io.pure_inv returned).1
          | ok value =>
            cases value
            obtain ⟨same, unchanged⟩ := io.pure_inv returned
            cases same
            cases unchanged
            obtain ⟨openedAt, opened, openedRan, continued⟩ := io.bind_inv resultRan
            cases opened with
            | error error => cases (io.pure_inv continued).1
            | ok opened =>
              obtain ⟨chmodAt, changed, changedRan, continued⟩ := io.bind_inv continued
              cases changed with
              | error error =>
                obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
                cases (io.pure_inv returned).1
              | ok value =>
                cases value
                obtain ⟨validatedAt, validated, validatedRan, returned⟩ := io.bind_inv continued
                cases validated with
                | error error =>
                  obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
                  cases (io.pure_inv returned).1
                | ok identity =>
                  obtain ⟨same, unchanged⟩ := io.pure_inv returned
                  cases same
                  cases unchanged
                  unfold openPrivateOutputAt at openedRan
                  split at openedRan
                  · cases (io.pure_inv openedRan).1
                  · obtain ⟨fresh, lease, bound, active⟩ := native.openedAt directory _ _ _ directoryAt openedAt descriptor openedRan
                    have distinct : directory ≠ descriptor := by
                      intro same
                      rw [same] at directoryBound
                      have retired := fresh directoryLease directoryBound
                      rw [directoryActive] at retired
                      cases retired
                    have first := chmod_frame io native [descriptor] descriptor openedAt chmodAt _ changedRan
                    have second := empty_file_validation_frame io native [descriptor] descriptor chmodAt resultAt _ validatedRan
                    have third := close_frame io native [descriptor] directory resultAt after _ (by simpa using distinct) closedRan
                    have frame := first.trans [descriptor] _ _ _ (second.trans [descriptor] _ _ _ third)
                    exact ⟨lease, (frame.descriptors descriptor (by simp)).trans bound,
                      frame.active descriptor lease (by simp) bound active⟩
    · cases (io.pure_inv execution).1
  · cases (io.pure_inv execution).1

theorem log_open_preserves_owned (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (allocation : AllocationFrames io) (owned : List Fd)
    (label : String) (path : System.FilePath) (before after : ResourceState) (descriptor : Fd)
    (initial : LiveOwned owned before) (execution : LogEffects.Opened io label path before descriptor after) :
    ResourceAdvance owned before after ∧ descriptor ∉ owned := by
  unfold LogEffects.Opened openSecureLog at execution
  split at execution
  · split at execution
    · obtain ⟨directoryAt, directory, directoryRan, continued⟩ := io.bind_inv execution
      cases directory with
      | error error => cases (io.pure_inv continued).1
      | ok directory =>
        obtain ⟨directoryFrame, directoryNotOwned⟩ := directory_open_preserves_owned io native allocation owned _ before directoryAt directory initial directoryRan
        have retained := initial.advance owned before directoryAt directoryFrame
        obtain ⟨resultAt, result, resultRan, continued⟩ := io.bind_inv continued
        obtain ⟨closedAt, closed, closedRan, returned⟩ := io.bind_inv continued
        cases result with
        | error error => cases (io.pure_inv returned).1
        | ok result =>
          cases closed with
          | error error =>
            obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
            cases (io.pure_inv returned).1
          | ok value =>
            cases value
            obtain ⟨same, unchanged⟩ := io.pure_inv returned
            cases same
            cases unchanged
            obtain ⟨openedAt, opened, openedRan, continued⟩ := io.bind_inv resultRan
            cases opened with
            | error error => cases (io.pure_inv continued).1
            | ok opened =>
              obtain ⟨chmodAt, changed, changedRan, continued⟩ := io.bind_inv continued
              cases changed with
              | error error =>
                obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
                cases (io.pure_inv returned).1
              | ok value =>
                cases value
                obtain ⟨validatedAt, validated, validatedRan, returned⟩ := io.bind_inv continued
                cases validated with
                | error error =>
                  obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
                  cases (io.pure_inv returned).1
                | ok identity =>
                  obtain ⟨same, unchanged⟩ := io.pure_inv returned
                  cases same
                  cases unchanged
                  unfold openPrivateOutputAt at openedRan
                  split at openedRan
                  · cases (io.pure_inv openedRan).1
                  · have openedFrame := allocation.openedAt owned directory _ _ _ directoryAt openedAt _ retained openedRan
                    have chmodFrame := chmod_frame io native owned descriptor openedAt chmodAt _ changedRan
                    have checkedFrame := empty_file_validation_frame io native owned descriptor chmodAt resultAt _ validatedRan
                    have closedFrame := close_frame io native owned directory resultAt after _ directoryNotOwned closedRan
                    refine ⟨directoryFrame.trans owned _ _ _ (openedFrame.trans owned _ _ _
                      (chmodFrame.trans owned _ _ _ (checkedFrame.trans owned _ _ _ closedFrame))), ?_⟩
                    intro member
                    obtain ⟨lease, bound, active⟩ := retained descriptor member
                    have retired := (native.openedAt directory _ _ _ directoryAt openedAt descriptor openedRan).1 lease bound
                    rw [active] at retired
                    cases retired
    · cases (io.pure_inv execution).1
  · cases (io.pure_inv execution).1

def CreatedLeases (owner : LaunchCleanupOwner) : Prop :=
  owner.RuntimeControl (fun descriptor _ _ _ => ∃ (world : ResourceState) (lease : Nat),
    world.descriptors descriptor = some lease ∧ world.retired lease = false) ∧
  owner.PumpCell .stdout (fun log _ => ∃ (world : ResourceState) (lease : Nat), world.descriptors log = some lease ∧ world.retired lease = false) ∧
  owner.PumpCell .stderr (fun log _ => ∃ (world : ResourceState) (lease : Nat), world.descriptors log = some lease ∧ world.retired lease = false)

theorem created_resources_have_leases (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (owner : LaunchCleanupOwner) (source : owner.CreatedResources io) : CreatedLeases owner := by
  obtain ⟨before, after, directoryPath, stdoutPath, stderrPath, directoryAt, stdoutAt, directory, stdout, stderr⟩ := source
  exact ⟨⟨directoryAt, directory_open_creates_lease io native directoryPath before directoryAt _ directory⟩,
    ⟨stdoutAt, log_open_creates_lease io native "stdout log" stdoutPath directoryAt stdoutAt _ stdout⟩,
    ⟨after, log_open_creates_lease io native "stderr log" stderrPath stdoutAt after _ stderr⟩⟩

def LiveLocalDescriptors (owner : LaunchCleanupOwner) (state : ResourceState) : Prop :=
  owner.RuntimeControl (fun directory _ _ _ => owner.PumpCell .stdout (fun stdout _ =>
    owner.PumpCell .stderr (fun stderr _ =>
      LiveOwned [directory, stdout, stderr] state ∧ directory ≠ stdout ∧ directory ≠ stderr ∧ stdout ≠ stderr)))

def JointlyCreatedLeases (owner : LaunchCleanupOwner) : Prop := ∃ state, LiveLocalDescriptors owner state

theorem created_resources_jointly_owned_at (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (allocation : AllocationFrames io) (owner : LaunchCleanupOwner) (before after : ResourceState)
    (source : owner.CreatedResourcesBetween io before after) : LiveLocalDescriptors owner after := by
  obtain ⟨directoryPath, stdoutPath, stderrPath, directoryAt, stdoutAt, directory, stdout, stderr⟩ := source
  obtain ⟨directoryLease, directoryBound, directoryActive⟩ := directory_open_creates_lease io native directoryPath before directoryAt _ directory
  have directoryOwned : LiveOwned [owner.resources.runtimeDirectory.descriptor] directoryAt := by
    intro descriptor member
    rcases List.mem_singleton.mp member with rfl
    exact ⟨directoryLease, directoryBound, directoryActive⟩
  obtain ⟨stdoutFrame, stdoutDistinct⟩ := log_open_preserves_owned io native allocation _ "stdout log" stdoutPath directoryAt stdoutAt _ directoryOwned stdout
  obtain ⟨stdoutLease, stdoutBound, stdoutActive⟩ := log_open_creates_lease io native "stdout log" stdoutPath directoryAt stdoutAt _ stdout
  have firstOwned : LiveOwned [owner.resources.runtimeDirectory.descriptor, owner.resources.stdoutLog] stdoutAt := by
    intro descriptor member
    rcases List.mem_cons.mp member with rfl | member
    · exact directoryOwned.advance _ _ _ stdoutFrame _ (by simp)
    · have same := List.mem_singleton.mp member
      subst descriptor
      exact ⟨stdoutLease, stdoutBound, stdoutActive⟩
  obtain ⟨stderrFrame, stderrDistinct⟩ := log_open_preserves_owned io native allocation _ "stderr log" stderrPath stdoutAt after _ firstOwned stderr
  obtain ⟨stderrLease, stderrBound, stderrActive⟩ := log_open_creates_lease io native "stderr log" stderrPath stdoutAt after _ stderr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro descriptor member
    rcases List.mem_cons.mp member with rfl | member
    · exact firstOwned.advance _ _ _ stderrFrame _ (by simp)
    · rcases List.mem_cons.mp member with rfl | member
      · exact firstOwned.advance _ _ _ stderrFrame _ (by simp)
      · have same := List.mem_singleton.mp member
        subst descriptor
        exact ⟨stderrLease, stderrBound, stderrActive⟩
  · intro same
    exact stdoutDistinct (by simp [same])
  · intro same
    exact stderrDistinct (by simp [same])
  · intro same
    exact stderrDistinct (by simp [same])

theorem created_resources_are_jointly_owned (io : MonadSemantics IO ResourceState) (native : NativeBoundary io)
    (allocation : AllocationFrames io) (owner : LaunchCleanupOwner) (source : owner.CreatedResources io) :
    JointlyCreatedLeases owner := by
  obtain ⟨before, after, source⟩ := source
  exact ⟨after, created_resources_jointly_owned_at io native allocation owner before after source⟩

def LocalPreparationBoundary (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) : Prop :=
  owner.RuntimeControl (fun directory _ _ _ => owner.PumpCell .stdout (fun stdout _ =>
    owner.PumpCell .stderr (fun stderr _ =>
      RandomBoundary io [directory, stdout, stderr] ∧ PreparationBoundary io [directory, stdout, stderr])))

theorem before_spawn_retains_local_descriptors (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : NativeBoundary io) (allocation : AllocationFrames io) (owner : LaunchCleanupOwner)
    (preparation : LocalPreparationBoundary io owner) (child : IO.Process.Child PipedConfig) (before after : ResourceState)
    (source : owner.BeforeSpawn io child before after) : LiveLocalDescriptors owner after := by
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments,
    created, named, environmentRan, allocated, spawned⟩ := source
  have initial := created_resources_jointly_owned_at io native allocation owner before createdAt created
  have frame := fresh_ready_name_frame io runtime _ preparation.1 createdAt namedAt _ named
  have frame := frame.trans _ _ _ _ (preparation.2.environment environmentRan)
  have frame := frame.trans _ _ _ _ (allocated_cells_frame io _ preparation.2 owner environmentAt spawnBefore allocated)
  have frame := frame.trans _ _ _ _ (preparation.2.spawn spawned)
  exact ⟨initial.1.advance _ _ _ frame, initial.2⟩

theorem before_spawn_allocates_owned_directory (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : NativeBoundary io) (allocation : AllocationFrames io) (owner : LaunchCleanupOwner)
    (preparation : LocalPreparationBoundary io owner) (child : IO.Process.Child PipedConfig) (before after : ResourceState)
    (source : owner.BeforeSpawn io child before after) :
    owner.RuntimeControl (fun directory readyName _ mutex => ∃ allocationBefore initialized lease,
      io.execute (liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned :
        RuntimeDirectoryEffects.CacheState directory readyName))) allocationBefore mutex initialized ∧
      initialized.descriptors directory = some lease) := by
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments,
    created, named, environmentRan, allocated, spawned⟩ := source
  have initial := created_resources_jointly_owned_at io native allocation owner before createdAt created
  have frame := fresh_ready_name_frame io runtime _ preparation.1 createdAt namedAt _ named
  have frame := frame.trans _ _ _ _ (preparation.2.environment environmentRan)
  obtain ⟨supervisorAt, targetAt, runtimeAt, stdoutAt, stderrAt, custodyAt, containmentAt, childAt, releaseAt, rootAt,
    supervisor, target, runtimeCell, _⟩ := allocated
  have frame := frame.trans _ _ _ _ (preparation.2.mutex supervisor)
  have frame := frame.trans _ _ _ _ (preparation.2.mutex target)
  have frame := frame.trans _ _ _ _ (preparation.2.mutex runtimeCell)
  obtain ⟨lease, bound, _⟩ := initial.1.advance _ _ _ frame owner.resources.runtimeDirectory.descriptor (by simp)
  exact ⟨targetAt, runtimeAt, lease, runtimeCell, bound⟩

theorem before_spawn_initializes_root_authority (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (allocation : Memory.AllocationBoundary (Option RootEffects.Observation) ResourceState io roots)
    (native : SpawnIdentityBoundary names io) (owner : LaunchCleanupOwner)
    (frames : owner.RootControl (fun mutex _ => RootAllocationFrames io roots mutex))
    (child : IO.Process.Child PipedConfig) (before after : ResourceState)
    (source : owner.BeforeSpawn io child before after) :
    owner.RootControl (fun mutex _ => roots.contents mutex after none ∧
      RootCacheInvariant child.pid (names.child child) after none) := by
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments,
    created, named, environmentRan, allocated, spawned⟩ := source
  obtain ⟨supervisorAt, targetAt, runtimeAt, stdoutAt, stderrAt, custodyAt, containmentAt, childAt, releaseAt, rootAt,
    supervisor, target, runtime, stdout, stderr, custody, containment, child, release, root, completion⟩ := allocated
  have initialized := allocation.initialized root
  have retained := frames.mutex completion initialized
  exact ⟨frames.spawn spawned retained, native.spawned spawned⟩

def LocalPublicationBoundary (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io) (owner : LaunchCleanupOwner) : Prop :=
  owner.RuntimeControl (fun directory _ _ _ => owner.PumpCell .stdout (fun stdout _ =>
    owner.PumpCell .stderr (fun stderr _ => PublicationBoundary io memory [directory, stdout, stderr])))

theorem before_workers_retains_local_descriptors (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io) (owner : LaunchCleanupOwner)
    (native : LocalPublicationBoundary io memory owner) (child : IO.Process.Child PipedConfig)
    (before after : ResourceState) (initial : LiveLocalDescriptors owner before)
    (source : owner.BeforeWorkers io child before after) : LiveLocalDescriptors owner after := by
  obtain ⟨childAt, retainedAt, retained, childPublished, ownerPublished, targeted⟩ := source
  have frame := mutex_set_frame io memory _ native _ _ before childAt childPublished
  have frame := frame.trans _ _ _ _ (native.reference ownerPublished)
  have frame := frame.trans _ _ _ _ (mutex_set_frame io memory _ native _ _ retainedAt after targeted)
  exact ⟨initial.1.advance _ _ _ frame, initial.2⟩

theorem before_workers_retains_root_authority (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (native : owner.RootControl (fun mutex _ => RootPublicationBoundary io memory roots mutex (names.child child)))
    (before after : ResourceState)
    (initial : owner.RootControl (fun mutex _ => roots.contents mutex before none ∧
      RootCacheInvariant child.pid (names.child child) before none))
    (source : owner.BeforeWorkers io child before after) :
    owner.RootControl (fun mutex _ => roots.contents mutex after none ∧
      RootCacheInvariant child.pid (names.child child) after none) := by
  obtain ⟨childAt, retainedAt, retained, childPublished, ownerPublished, targeted⟩ := source
  have first := mutex_set_preserves_root io memory roots _ (names.child child) native _ _ before childAt childPublished
  have second := native.reference ownerPublished
  have last := mutex_set_preserves_root io memory roots _ (names.child child) native _ _ retainedAt after targeted
  have frame := first.trans io roots _ _ _ _ _ (second.trans io roots _ _ _ _ _ last)
  exact ⟨frame.contents none initial.1,
    initial.2.advance child.pid (names.child child) before after none frame.resources (fun _ => frame.unreaped)⟩

theorem local_signal_retains_spawned_identity (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (allocation : Memory.AllocationBoundary (Option RootEffects.Observation) ResourceState io roots)
    (spawn : SpawnIdentityBoundary names io) (rootNative : RootBoundary names io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (creation : owner.RootControl (fun mutex _ => RootAllocationFrames io roots mutex))
    (publication : owner.RootControl (fun mutex _ => RootPublicationBoundary io memory roots mutex (names.child child)))
    (children : owner.ChildCell (ChildRetirement.ReadControlInvariant names io (memory _) child.pid (names.child child) (names.stdin child)))
    (reaping : ReapCellFrames io (memory (Option StdinEffects.ChildState)) (names.child child))
    (before spawned initialized current : ResourceState) (cached : Option RootEffects.Observation)
    (birth : owner.BeforeSpawn io child before spawned) (published : owner.BeforeWorkers io child spawned initialized)
    (source : owner.RootProducersControl (fun wait poll =>
      ∃ history : RootHistory io roots wait poll (RootEffects.pollChecked child) (initialized, none) (current, cached),
        history.ReapExclusive (names.child child)))
    (actual : UInt32) (trace : List (Event RootEffects.Operation))
    (invoked : Invokes (RootEffects.signalLocal cached child.pid) trace (.kill actual)) :
    current.kernel.currentPid actual = some (names.child child) ∧ current.kernel.rootReaped (names.child child) = false := by
  have born := before_spawn_initializes_root_authority names io roots allocation spawn owner creation child before spawned birth
  have ready := before_workers_retains_root_authority names io memory roots owner child publication spawned initialized born published
  have authority := retained_root_history_authority names io rootNative (memory _) roots owner child.pid
    (names.child child) (names.stdin child) children reaping child rfl rfl initialized (current, cached)
    ready.2.1 ready.2.2 source
  exact local_signal_refines_identity child.pid actual (names.child child) current cached trace authority invoked

structure PumpPrefixBoundary (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owned : List Fd) : Prop where
  read : ∀ handle count, partialIO.Frames (ResourceAdvance owned) (Native.handleReadSomeRaw handle count)
  write : ∀ descriptor bytes offset count,
    partialIO.Frames (ResourceAdvance owned) (Native.writeRaw descriptor bytes offset count)
  sync : ∀ descriptor, partialIO.Frames (ResourceAdvance owned) (Native.fsyncRaw descriptor)
  close : ∀ descriptor, descriptor ∉ owned →
    partialIO.Frames (ResourceAdvance owned) (Native.closeRaw descriptor)

structure CallbackPrefixBoundary (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (owned : List Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit) : Prop where
  sink : ∀ callback, sink = some callback → ∀ bytes,
    partialIO.Frames (ResourceAdvance owned) (callback bytes)
  ending : ∀ callback, endAction = some callback → partialIO.Frames (ResourceAdvance owned) callback
  contain : partialIO.Frames (ResourceAdvance owned) contain

theorem write_all_prefix_frame (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (owned : List Fd) (native : PumpPrefixBoundary io partialIO owned) (descriptor : Fd) (bytes : ByteArray) :
    partialIO.Frames (ResourceAdvance owned) (writeAll descriptor bytes) := by
  unfold writeAll
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  · refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_
      (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
    apply Machine.interpret_frames io partialIO runtime _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
    intro offset
    dsimp only [WriteEffects.machine, WriteEffects.step]
    split
    · trivial
    · refine ⟨native.write _ _ _ _, ?_⟩
      intro result
      cases result <;> dsimp only <;> split <;> try trivial
      split <;> trivial

theorem pump_read_prefix_frame (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (owned : List Fd) (native : PumpPrefixBoundary io partialIO owned)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain)
    {value : Type} (operation : PumpEffects.ReadOperation value) :
    partialIO.Frames (ResourceAdvance owned) (PumpEffects.invokeRead sink endAction operation) := by
  cases operation with
  | read source =>
      dsimp only [PumpEffects.invokeRead, handleReadSome]
      split
      · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
      · exact native.read _ _
  | write descriptor bytes => exact write_all_prefix_frame io partialIO runtime owned native descriptor bytes
  | sink bytes =>
      apply PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans owned)
      · cases sink with
        | none =>
          exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
            (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
            (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
        | some callback =>
          exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
            (callbacks.sink callback rfl bytes)
            (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
      · intro error
        exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  | endCallback =>
      apply PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans owned)
      · cases endAction with
        | none =>
          exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
            (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
            (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
        | some callback =>
          exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
            (callbacks.ending callback rfl)
            (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
      · intro error
        exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

theorem pump_body_prefix_frame (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (owned : List Fd) (native : PumpPrefixBoundary io partialIO owned)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain)
    (stream : OutputStream) (source : IO.FS.Handle) (log : Fd) (hasSink hasEnd : Bool) (initial : Nat) :
    partialIO.Frames (ResourceAdvance owned)
      ((PumpEffects.machine stream source log hasSink hasEnd).interpret (PumpEffects.invokeRead sink endAction) initial) := by
  apply Machine.interpret_frames io partialIO runtime _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
  intro count
  refine ⟨pump_read_prefix_frame io partialIO runtime exceptions catching owned native sink endAction contain callbacks _, ?_⟩
  intro result
  cases result with
  | error error => dsimp only; split <;> trivial
  | ok bytes =>
    dsimp only
    split
    · split
      · refine ⟨pump_read_prefix_frame io partialIO runtime exceptions catching owned native sink endAction contain callbacks _, ?_⟩
        intro result
        trivial
      · trivial
    · refine ⟨pump_read_prefix_frame io partialIO runtime exceptions catching owned native sink endAction contain callbacks _, ?_⟩
      intro result
      cases result with
      | error error => trivial
      | ok value =>
        cases value
        dsimp only
        split
        · refine ⟨pump_read_prefix_frame io partialIO runtime exceptions catching owned native sink endAction contain callbacks _, ?_⟩
          intro result
          trivial
        · trivial

theorem run_pump_prefix_preserves_other_descriptors (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (owned : List Fd) (native : PumpPrefixBoundary io partialIO owned)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain) (separate : log ∉ owned) :
    partialIO.Frames (ResourceAdvance owned) (runPump child stream log sink endAction contain) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_ ?_
  · apply Program.interpret_frames io partialIO _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
    refine ⟨pump_body_prefix_frame io partialIO runtime exceptions catching owned native sink endAction contain callbacks _ _ _ _ _ _, ?_⟩
    intro body
    refine ⟨?_, ?_⟩
    · dsimp only [PumpEffects.invoke, fsync]
      split
      · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
      · exact native.sync log
    · intro synced
      refine ⟨?_, ?_⟩
      · dsimp only [PumpEffects.invoke, ProcessGuard.Posix.close]
        split
        · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
        · exact native.close log separate
      · intro closed
        have containFrame : partialIO.Frames (ResourceAdvance owned)
            (PumpEffects.invoke sink endAction contain .contain) :=
          PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans owned)
            contain _ callbacks.contain (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
        rcases body with ⟨body, certificate⟩
        cases body with
        | error error => exact ⟨containFrame, fun _ => trivial⟩
        | ok count =>
          cases synced with
          | error error => exact ⟨containFrame, fun _ => trivial⟩
          | ok value =>
            cases value
            cases closed with
            | error error => exact ⟨containFrame, fun _ => trivial⟩
            | ok value => cases value; trivial
  · intro result
    rcases result with ⟨result, certificate⟩
    cases result <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

theorem start_worker_preserves_other_descriptors (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (owned : List Fd)
    (administrative : ∀ before after, scheduler.administrative before after → ResourceAdvance owned before after)
    (native : PumpPrefixBoundary io partialIO owned)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain) (separate : log ∉ owned)
    (before after : ResourceState) (worker : PumpEffects.Worker stream)
    (execution : base.execute (PumpEffects.startWorker child stream log sink endAction contain) before worker after) :
    ResourceAdvance owned before after := by
  obtain ⟨returnedAt, checked, started, returned⟩ := base.bind_inv execution
  obtain ⟨_, unchanged⟩ := base.pure_inv returned
  cases unchanged
  exact TaskEffects.start_preserves base io partialIO scheduler _ (ResourceAdvance.trans owned) administrative
    _ (run_pump_prefix_preserves_other_descriptors io partialIO runtime exceptions catching owned native
      child stream log sink endAction contain callbacks separate) before after checked.val
    (TaskEffects.start_io_native base _ before after checked started)

theorem start_published_preserves_other_descriptors (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (owned : List Fd)
    (administrative : ∀ before after, scheduler.administrative before after → ResourceAdvance owned before after)
    (native : PumpPrefixBoundary io partialIO owned)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain) (separate : log ∉ owned)
    (destination : IO.Ref (Option (PumpEffects.Worker stream)))
    (publication : ∀ value before after, io.execute (destination.set value) before () after → ResourceAdvance owned before after)
    (before after : ResourceState) (worker : PumpEffects.Worker stream)
    (execution : io.execute (PumpEffects.startPublished child stream log sink endAction contain destination)
      before worker after) : ResourceAdvance owned before after := by
  obtain ⟨startedAt, started, startedRan, continued⟩ := io.bind_inv execution
  obtain ⟨publishedAt, published, publishedRan, returned⟩ := io.bind_inv continued
  cases published
  obtain ⟨_, unchanged⟩ := io.pure_inv returned
  cases unchanged
  have frame := start_worker_preserves_other_descriptors base io partialIO runtime exceptions catching scheduler
    owned administrative native child stream log sink endAction contain callbacks separate before startedAt started
    (lifted.lift_inv startedRan)
  exact frame.trans owned _ _ _ (publication (some started) startedAt after publishedRan)

structure WorkerStartControl (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (owned : List Fd)
    (stream : OutputStream) (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) : Prop where
  administrative : ∀ before after, scheduler.administrative before after → ResourceAdvance owned before after
  native : PumpPrefixBoundary io partialIO owned
  callbacks : CallbackPrefixBoundary io partialIO owned sink endAction contain
  publication : ∀ value before after,
    io.execute (destination.set value) before () after → ResourceAdvance owned before after

theorem workers_start_with_original_leases (names : ResourceNames)
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (stdoutMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stdout)) ResourceState io)
    (stderrMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stderr)) ResourceState io)
    (child : IO.Process.Child PipedConfig) (directory stdoutLog stderrLog : Fd) (stdoutLease stderrLease : Nat)
    (stdoutSink : Option Sink) (stdoutEnd : Option (IO Unit)) (stderrSink : Option Sink) (contain : IO Unit)
    (stdoutCell : IO.Ref (Option (PumpEffects.Worker .stdout))) (stderrCell : IO.Ref (Option (PumpEffects.Worker .stderr)))
    (stdoutControl : WorkerLaunchResources names base io tasks child .stdout stdoutLog stdoutLease stdoutSink stdoutEnd contain)
    (stderrControl : WorkerLaunchResources names base io tasks child .stderr stderrLog stderrLease stderrSink none contain)
    (stdoutStart : WorkerStartControl base io partialIO scheduler [directory, stderrLog] .stdout stdoutSink stdoutEnd contain stdoutCell)
    (stderrStart : WorkerStartControl base io partialIO scheduler [directory] .stderr stderrSink none contain stderrCell)
    (before between after : ResourceState) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (separateOut : stdoutLog ∉ [directory, stderrLog]) (separateErr : stderrLog ≠ directory)
    (stdoutOwned : before.descriptors stdoutLog = some stdoutLease)
    (stderrOwned : before.descriptors stderrLog = some stderrLease)
    (startedOut : io.execute (PumpEffects.startPublished child .stdout stdoutLog stdoutSink stdoutEnd contain stdoutCell) before stdout between)
    (startedErr : io.execute (PumpEffects.startPublished child .stderr stderrLog stderrSink none contain stderrCell) between stderr after) :
    PairedPumpInvariant names base io tasks (names.handle (PumpEffects.source child .stdout)) stdoutLease
      (names.handle (PumpEffects.source child .stderr)) stderrLease stdout stderr ∧ ResourceAdvance [directory] before after := by
  have firstFrame := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
    [directory, stderrLog] stdoutStart.administrative stdoutStart.native child .stdout stdoutLog stdoutSink stdoutEnd contain
    stdoutStart.callbacks separateOut stdoutCell stdoutStart.publication before between stdout startedOut
  have stderrBound : between.descriptors stderrLog = some stderrLease :=
    (firstFrame.descriptors stderrLog (by simp)).trans stderrOwned
  obtain ⟨_, outCustody, outLease, outSource⟩ := start_published_refines_worker_ownership names base io lifted tasks
    .stdout stdoutMemory child stdoutLog stdoutLease stdoutSink stdoutEnd contain stdoutControl stdoutCell before between stdout stdoutOwned startedOut
  obtain ⟨_, errCustody, errLease, errSource⟩ := start_published_refines_worker_ownership names base io lifted tasks
    .stderr stderrMemory child stderrLog stderrLease stderrSink none contain stderrControl stderrCell between after stderr stderrBound startedErr
  have lastFrame := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
    [directory] stderrStart.administrative stderrStart.native child .stderr stderrLog stderrSink none contain
    stderrStart.callbacks (by simpa using separateErr) stderrCell stderrStart.publication between after stderr startedErr
  exact ⟨⟨outCustody, errCustody, outLease, errLease, outSource, errSource⟩,
    (firstFrame.restrict [directory, stderrLog] [directory] before between (by simp)).trans [directory] _ _ _ lastFrame⟩

theorem launched_handle_owns_workers (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (handle : Handle) (owner : LaunchCleanupOwner) (registration : Guard.Registration.Registration)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (stdoutSource stdoutLease stderrSource stderrLease : Nat)
    (source : handle.LaunchedFrom owner registration stdout stderr)
    (workers : PairedPumpInvariant names base io tasks stdoutSource stdoutLease stderrSource stderrLease stdout stderr) :
    handle.PumpWorkers (PairedPumpInvariant names base io tasks stdoutSource stdoutLease stderrSource stderrLease) := by
  change PairedPumpInvariant names base io tasks stdoutSource stdoutLease stderrSource stderrLease handle.stdoutPump handle.stderrPump
  rw [source.2.2.2.1, source.2.2.2.2.1]
  exact workers

end Process.LaunchResources
