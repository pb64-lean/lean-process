module

public import Process.RootAdmissionSource
import all Process.RootAdmissionSource
import all Process.Managed
import all Process.CompletionSource
import all ProcessGuard.Posix

public section

namespace Process.RootStartupSource

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource
open Process.RootAdmissionSource ProcessGuard.Posix

theorem startup_success_poll_suffix (directory : Fd) (name : String) (pid : UInt32)
    (deadline timeout : Nat) (trace : List (Event (StartupEffects.Operation directory name pid)))
    (ready : ReadyEffects.Accepted directory name pid)
    (execution : (StartupEffects.machine directory name pid deadline timeout).Executes () trace (.ok ready)) :
    ∃ preceding checked, checked.val = .ok true ∧
      trace = preceding ++ [⟨_, .poll, .ok none⟩, ⟨_, .ready, checked⟩] := by
  generalize stateEq : () = state at execution
  generalize resultEq : (Except.ok ready : StartupEffects.Result directory name pid) = result at execution
  induction execution with
  | done execution =>
    cases resultEq
    cases state
    obtain ⟨checked, positive, same⟩ := startup_step_success directory name pid deadline timeout _ _ execution
    exact ⟨[⟨_, .pumpError .stdout, none⟩, ⟨_, .pumpError .stderr, none⟩], checked, positive, same⟩
  | next execution remaining ih =>
    obtain ⟨preceding, checked, positive, same⟩ := ih (by cases ‹Unit›; rfl) resultEq
    exact ⟨_ ++ preceding, checked, positive, by rw [same, List.append_assoc]⟩

theorem startup_has_final_poll (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (child : IO.Process.Child PipedConfig) (directory : Fd) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (root : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (before after : world) (ready : ReadyEffects.Accepted directory name child.pid)
    (execution : io.execute (StartupEffects.awaitReady child directory name stdout stderr root timeout)
      before (.ok ready) after) :
    ∃ pollAt readAt checked,
      io.execute (root.atomically (RootEffects.pollCached (RootEffects.pollChecked child))) pollAt (.ok none) readAt ∧
      io.execute (ReadyEffects.checked directory name child.pid) readAt checked after ∧ checked.val = .ok true := by
  obtain ⟨timedAt, now, _, awaited⟩ := io.bind_inv execution
  obtain ⟨projectedAt, checked, ran, returned⟩ := io.bind_inv awaited
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases unchanged
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun before operation result after => io.execute (StartupEffects.invoke child directory name stdout stderr root operation) before result after)
    (StartupEffects.machine directory name child.pid (now + timeout * 1_000_000) timeout)
    (StartupEffects.invoke child directory name stdout stderr root) (fun ran => ran)
    () timedAt after checked ran
  rw [← same] at followed
  obtain ⟨preceding, positive, accepted, same⟩ := startup_success_poll_suffix directory name child.pid _ timeout trace ready followed
  rw [same] at observed
  obtain ⟨pollAt, _, suffix⟩ := observed.split
  cases suffix with
  | cons poll rest =>
    cases rest with
    | cons read done =>
      cases done
      exact ⟨pollAt, _, positive, poll, read, accepted⟩

structure ReadyNative (io : MonadSemantics IO ResourceState) (identity : Nat) : Prop where
  opened : ∀ directory name flags mode before after result,
    io.execute (Native.openAtRaw directory name flags mode) before result after → Neutral identity before after
  stat : ∀ descriptor before after result,
    io.execute (Native.fstatRaw descriptor) before result after → Neutral identity before after
  owner : ∀ before after result,
    io.execute Native.geteuidRaw before result after → Neutral identity before after
  read : ∀ descriptor maximum before after result,
    io.execute (Native.readRaw descriptor maximum) before result after → Neutral identity before after
  close : ∀ descriptor before after result,
    io.execute (Native.closeRaw descriptor) before result after → Neutral identity before after

theorem ready_read_is_neutral (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (identity : Nat) (native : ReadyNative io identity) (descriptor : Fd) (before after : ResourceState)
    (checked : {result : Except Error ByteArray // ∃ trace, (ReadyEffects.readMachine descriptor).Executes ByteArray.empty trace result})
    (execution : io.execute (ReadyEffects.readChecked descriptor) before checked after) : Neutral identity before after := by
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => Neutral identity before after) (ReadyEffects.readMachine descriptor)
    ReadyEffects.invokeRead (by
      intro value operation before after result ran
      cases operation with
      | read descriptor count =>
        change io.execute (ProcessGuard.Posix.read descriptor count) before result after at ran
        unfold ProcessGuard.Posix.read at ran
        split at ran
        · obtain ⟨_, unchanged⟩ := io.pure_inv ran
          exact unchanged ▸ Neutral.refl identity before
        · exact native.read descriptor count before after result ran)
    ByteArray.empty before after checked execution
  have historyFrame : ∀ {first last : ResourceState} {trace : List (Event ReadyEffects.ReadOperation)},
      Observes (fun before _ _ after => Neutral identity before after) first trace last → Neutral identity first last := by
    intro first last trace history
    induction history with
    | nil => exact Neutral.refl identity _
    | cons frame rest ih => exact frame.trans identity _ _ _ ih
  exact historyFrame observed

theorem ready_check_is_neutral (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (identity : Nat) (native : ReadyNative io identity) (directory : Fd) (name : String) (pid : UInt32)
    (before after : ResourceState)
    (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name pid) trace result})
    (execution : io.execute (ReadyEffects.checked directory name pid) before checked after)
    (positive : checked.val = .ok true) : Neutral identity before after := by
  obtain ⟨openedAt, readAt, descriptor, size, payload, opened, bytes, openedRan, openedEq, readRan, bytesEq, closeRan, parsed⟩ :=
    Readiness.checked_io_provenance io directory name pid before after checked execution positive
  obtain ⟨statedAt, ownedAt, stat, owner, openRan, statRan, ownerRan, authenticated, sizeEq⟩ :=
    Readiness.open_io_provenance io directory descriptor name _ size before openedAt opened openedRan openedEq
  have openedFrame := native.opened directory name _ _ before statedAt _ openRan
  obtain ⟨sampledAt, sampled, sampledRan, returned⟩ := io.bind_inv statRan
  have statFrame : Neutral identity statedAt ownedAt := by
    cases sampled <;> obtain ⟨_, unchanged⟩ := io.pure_inv returned <;>
      exact unchanged ▸ native.stat descriptor statedAt sampledAt _ sampledRan
  have ownerFrame := native.owner ownedAt openedAt owner ownerRan
  have readFrame := ready_read_is_neutral io runtime identity native descriptor openedAt readAt bytes readRan
  have closeFrame : Neutral identity readAt after := by
    unfold ProcessGuard.Posix.close at closeRan
    split at closeRan
    · obtain ⟨_, unchanged⟩ := io.pure_inv closeRan
      exact unchanged ▸ Neutral.refl identity readAt
    · exact native.close descriptor readAt after _ closeRan
  exact openedFrame.trans identity _ _ _ (statFrame.trans identity _ _ _
    (ownerFrame.trans identity _ _ _ (readFrame.trans identity _ _ _ closeFrame)))

theorem startup_retains_spawned_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io) (partialIO : PrefixSemantics IO io) (rootNative : RootBoundary names io)
    (exceptions : ExceptionBoundary IO io) (handlers : HandlerFailures io exceptions)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      roots.atomic prefixRoots.atomic atomicExceptions)
    (faults : AtomicFailures io exceptions roots atomicExceptions)
    (allocation : Memory.AllocationBoundary (Option RootEffects.Observation) ResourceState io roots)
    (spawn : LaunchResources.SpawnIdentityBoundary names io) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig)
    (creation : owner.RootControl (fun mutex _ => LaunchResources.RootAllocationFrames io roots mutex))
    (publication : owner.RootControl (fun mutex _ => LaunchResources.RootPublicationBoundary io memory roots mutex (names.child child)))
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (birthBefore spawnedAt anchor before after : ResourceState)
    (born : owner.BeforeSpawn io child birthBefore spawnedAt)
    (published : owner.BeforeWorkers io child spawnedAt anchor)
    (source : owner.RootControl (fun mutex _ => Nonempty (NativeSince names io roots atomicExceptions child mutex anchor)))
    (departing : owner.RootControl (fun mutex _ => ∀ first last, roots.leave mutex first last → Neutral (names.child child) first last))
    (directory : Fd) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (timeout : Nat) (ready : ReadyEffects.Accepted directory name child.pid)
    (readNative : ReadyNative io (names.child child))
    (execution : owner.RootControl (fun mutex _ => io.execute
      (StartupEffects.awaitReady child directory name stdout stderr mutex timeout) before (.ok ready) after)) :
    after.kernel.currentPid child.pid = some (names.child child) ∧ after.kernel.rootReaped (names.child child) = false := by
  obtain ⟨pollAt, readAt, checked, polled, read, positive⟩ := startup_has_final_poll io runtime child directory name stdout stderr
    _ timeout before after ready execution
  have original := launched_poll_none_retains_spawned_identity names io partialIO rootNative exceptions handlers
    memory roots prefixRoots atomicExceptions catching faults allocation spawn owner child creation publication signal
    birthBefore spawnedAt anchor pollAt readAt born published source departing polled
  have frame := ready_check_is_neutral io runtime (names.child child) readNative directory name child.pid readAt after checked read positive
  exact RootCacheInvariant.advance child.pid (names.child child) readAt after none original frame.1 (fun _ => frame.2)

end Process.RootStartupSource
