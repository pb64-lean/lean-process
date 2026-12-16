module

public import Process.LaunchResources
import all Process.LaunchResources
import all Process.Managed
import all Process.CompletionSource
import all Process.Effect

public section

namespace Process.StartupResources

open Process.Effect Process.Managed Process.Settlement Process.CompletionSource
open Process.LaunchResources ProcessGuard.Posix

theorem finished_error_success_source (base : MonadSemantics BaseIO world)
    (io : MonadSemantics IO world) (lifted : BaseLiftBoundary base io)
    (worker : PumpEffects.Worker stream) (before after : world)
    (execution : io.execute (PumpEffects.finishedError worker) before none after) :
    base.execute (IO.hasFinished worker.task) before false after ∨
      ∃ checkedAt success, base.execute (IO.hasFinished worker.task) before true checkedAt ∧
        base.execute (IO.wait worker.task) checkedAt (.ok (.ok success)) after := by
  obtain ⟨checkedAt, finished, checked, continued⟩ := io.bind_inv execution
  have checked := lifted.lift_inv checked
  cases finished with
  | false =>
      obtain ⟨_, same⟩ := io.pure_inv continued
      cases same
      exact .inl checked
  | true =>
      obtain ⟨joinedAt, joined, waited, returned⟩ := io.bind_inv continued
      have waited := lifted.lift_inv waited
      cases joined with
      | error error => have impossible := (io.pure_inv returned).1; cases impossible
      | ok joined =>
        cases joined with
        | error error => have impossible := (io.pure_inv returned).1; cases impossible
        | ok success =>
          obtain ⟨_, same⟩ := io.pure_inv returned
          cases same
          exact .inr ⟨checkedAt, success, checked, waited⟩

structure WorkerBorrow (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (worker : PumpEffects.Worker stream) (directory : Fd) (lease : Nat) where
  child : IO.Process.Child PipedConfig
  log : Fd
  sink : Option Sink
  endAction : Option (IO Unit)
  contain : IO Unit
  initial : ResourceState
  separate : log ≠ directory
  origin : tasks.origin worker.task (runPump child stream log sink endAction contain) initial
  begins : ∀ before,
    tasks.begins worker.task (runPump child stream log sink endAction contain) initial before →
      before.descriptors directory = some lease ∧ before.retired lease = false
  finishes : ∀ before after, tasks.finishes worker.task before after →
    ResourceAdvance [directory] before after

structure TaskStatusFrames (base : MonadSemantics BaseIO ResourceState) (owned : List Fd) : Prop where
  finished : ∀ {value : Type} {task : Task value} {before after result},
    base.execute (IO.hasFinished task) before result after → ResourceAdvance owned before after

theorem finished_error_preserves_borrow (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (tasks : TaskEffects.Boundary base io) (waits : TaskFrameBoundary base)
    (worker : PumpEffects.Worker stream) (directory : Fd) (lease : Nat)
    (borrow : WorkerBorrow base io tasks worker directory lease)
    (status : TaskStatusFrames base [directory]) (native : PumpPrefixBoundary io partialIO [directory])
    (callbacks : CallbackPrefixBoundary io partialIO [directory] borrow.sink borrow.endAction borrow.contain)
    (before after : ResourceState) (bound : before.descriptors directory = some lease)
    (execution : io.execute (PumpEffects.finishedError worker) before none after) :
    ResourceAdvance [directory] before after := by
  rcases finished_error_success_source base io lifted worker before after execution with checked | ⟨checkedAt, success, checked, waited⟩
  · exact status.finished checked
  · obtain ⟨workerBefore, workerAfter, began, finished, ran⟩ := tasks.joins borrow.origin waited
    obtain ⟨workerBound, workerActive⟩ := borrow.begins workerBefore began
    have ranFrame := run_pump_prefix_preserves_other_descriptors io partialIO runtime exceptions catching
      [directory] native borrow.child stream borrow.log borrow.sink borrow.endAction borrow.contain callbacks
      (by simpa using borrow.separate) workerBefore workerAfter (partialIO.returned ran)
    have workerFrame := ranFrame.trans [directory] _ _ _ (borrow.finishes workerAfter after finished)
    have frame := (status.finished checked).forget [directory] before checkedAt
    have frame := frame.trans [] _ _ _ (waits.wait waited)
    refine { frame with descriptors := ?_, active := ?_ }
    · intro descriptor member
      have same : descriptor = directory := by simpa using member
      subst descriptor
      exact ((workerFrame.descriptors directory (by simp)).trans workerBound).trans bound.symm
    · intro descriptor otherLease member otherBound active
      have same : descriptor = directory := by simpa using member
      subst descriptor
      have sameLease : otherLease = lease := Option.some.inj (otherBound.symm.trans bound)
      subst otherLease
      exact workerFrame.active directory lease (by simp) workerBound workerActive

theorem poll_none_native (io : MonadSemantics IO world) (catching : CatchBoundary IO io)
    (child : IO.Process.Child config) (before after : world)
    (execution : io.execute (RootEffects.pollChecked child) before (.ok none) after) :
    io.execute (waitPidNoHang child.pid) before (.ok none) after ∨
      io.execute (waitPidNoHang child.pid) before (.error Errno.interrupted) after := by
  obtain ⟨sampledAt, checked, polled, returned⟩ := io.bind_inv execution
  rcases checked with ⟨result, certificate⟩
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => io.execute (RootEffects.invoke operation) before result after)
    RootEffects.invoke (fun ran => ran) _ before sampledAt ⟨result, certificate⟩ polled
  cases followed with
  | call followed =>
    cases followed
    cases observed with
    | cons sampled rest =>
      cases rest
      cases result with
      | error error => cases (io.pure_inv returned).1
      | ok result =>
        cases result with
        | some code => cases (io.pure_inv returned).1
        | none =>
          obtain ⟨_, unchanged⟩ := io.pure_inv returned
          cases unchanged
          have original := catch_error_success io catching _ id before after none sampled
          obtain ⟨sampledAt, result, ran, returned⟩ := io.bind_inv original
          obtain ⟨same, unchanged⟩ := io.pure_inv returned
          cases unchanged
          cases result with
          | ok status =>
            cases status with
            | none => exact .inl ran
            | some status => cases same
          | error error =>
            by_cases equal : error = Errno.interrupted
            · exact .inr (equal ▸ ran)
            · simp [RootEffects.pollResult, Model.Managed.waitFailure, equal] at same

theorem poll_cached_none_source (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option RootEffects.Observation) world io)
    (sample : IO (Except IO.Error (Option RootEffects.Observation)))
    (before after : world × Option RootEffects.Observation)
    (execution : memory.atomic.execute (RootEffects.pollCached sample) before (.ok none) after) :
    io.execute sample before.1 (.ok none) after.1 := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨_, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some observation => cases (memory.atomic.pure_inv continued).1
  | none =>
    obtain ⟨sampledAt, sampled, executed, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨_, sampledExecution⟩ := memory.lift_inv executed
    cases sampled with
    | error error => cases (memory.atomic.pure_inv continued).1
    | ok sampled =>
      cases sampled with
      | none =>
        obtain ⟨_, unchanged⟩ := memory.atomic.pure_inv continued
        cases unchanged
        exact sampledExecution
      | some observation =>
        obtain ⟨storedAt, ignored, stored, returned⟩ := memory.atomic.bind_inv continued
        cases (memory.atomic.pure_inv returned).1

structure PollFrames (io : MonadSemantics IO ResourceState) (owned : List Fd) : Prop where
  poll : ∀ {pid before after result},
    io.execute (waitPidNoHang pid) before result after → ResourceAdvance owned before after

structure LockedFrames (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary cell ResourceState io) (owned : List Fd) : Prop where
  enter : ∀ mutex before after, memory.enter mutex before after → ResourceAdvance owned before after
  leave : ∀ mutex before after, memory.leave mutex before after → ResourceAdvance owned before after

theorem poll_none_preserves_owned (io : MonadSemantics IO ResourceState) (catching : CatchBoundary IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owned : List Fd) (polling : PollFrames io owned) (locked : LockedFrames io memory owned)
    (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation))
    (before after : ResourceState)
    (execution : io.execute (rootExit.atomically (RootEffects.pollCached (RootEffects.pollChecked child)))
      before (.ok none) after) : ResourceAdvance owned before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, executed⟩ := memory.lock_inv execution
  have sampled := poll_cached_none_source io memory _ (first, initial) (last, final) executed
  have native := poll_none_native io catching child first last sampled
  have frame : ResourceAdvance owned first last := native.elim (fun ran => polling.poll ran) (fun ran => polling.poll ran)
  exact (locked.enter rootExit before first entered).trans owned _ _ _
    (frame.trans owned _ _ _ (locked.leave rootExit last after left))

structure ClockFrames (base : MonadSemantics BaseIO ResourceState) (owned : List Fd) : Prop where
  clock : ∀ {before after result},
    base.execute IO.monoNanosNow before result after → ResourceAdvance owned before after
  sleep : ∀ {milliseconds before after result},
    base.execute (IO.sleep milliseconds) before result after → ResourceAdvance owned before after

def Allowed (event : Event (StartupEffects.Operation directory name pid)) : Prop :=
  match event with
  | ⟨_, .pumpError _, result⟩ => result = none
  | ⟨_, .poll, result⟩ => result = .ok none
  | ⟨_, .ready, result⟩ => ∃ value, result.val = .ok value
  | ⟨_, .clock, _⟩ | ⟨_, .sleep, _⟩ => True
  | ⟨_, .raise _, result⟩ => nomatch result

theorem startup_step_continue (directory : Fd) (name : String) (pid : UInt32)
    (deadline timeout : Nat) (trace : List (Event (StartupEffects.Operation directory name pid)))
    (execution : Executes (StartupEffects.step directory name pid deadline timeout) trace (.inr ())) :
    ∃ checked now, checked.val = .ok false ∧ trace =
      [⟨_, .pumpError .stdout, none⟩, ⟨_, .pumpError .stderr, none⟩,
        ⟨_, .poll, .ok none⟩, ⟨_, .ready, checked⟩, ⟨_, .clock, now⟩, ⟨_, .sleep, ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail stdout
    cases stdout with
    | some error => cases execution
    | none =>
      cases execution with
      | call execution =>
        rename_i tail stderr
        cases stderr with
        | some error => cases execution
        | none =>
          cases execution with
          | call execution =>
            rename_i tail polled
            cases polled with
            | error error => cases execution with | call execution => contradiction
            | ok polled =>
              cases polled with
              | some observation => cases execution
              | none =>
                cases execution with
                | call execution =>
                  rename_i tail checked
                  rcases checked with ⟨result, evidence⟩
                  cases result with
                  | error error => cases execution
                  | ok result =>
                    cases result with
                    | true => cases execution
                    | false =>
                      cases execution with
                      | call execution =>
                        rename_i tail now
                        dsimp only at execution
                        split at execution
                        · cases execution
                        · cases execution with
                          | call execution => cases execution; exact ⟨⟨.ok false, evidence⟩, now, rfl, rfl⟩

theorem startup_success_allowed (directory : Fd) (name : String) (pid : UInt32)
    (deadline timeout : Nat) (trace : List (Event (StartupEffects.Operation directory name pid)))
    (ready : ReadyEffects.Accepted directory name pid)
    (execution : (StartupEffects.machine directory name pid deadline timeout).Executes () trace (.ok ready)) :
    ∀ event ∈ trace, Allowed event := by
  generalize stateEq : () = state at execution
  generalize resultEq : (Except.ok ready : StartupEffects.Result directory name pid) = result at execution
  induction execution with
  | done execution =>
    cases resultEq
    cases state
    obtain ⟨checked, positive, same⟩ := startup_step_success directory name pid deadline timeout _ _ execution
    rw [same]
    intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨true, positive⟩
  | @next iteration first nextIteration rest value execution remaining ih =>
    cases nextIteration
    obtain ⟨checked, now, negative, same⟩ := startup_step_continue directory name pid deadline timeout _ execution
    intro event member
    rw [List.mem_append] at member
    rcases member with here | later
    · rw [same] at here
      simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact ⟨false, negative⟩
      · trivial
      · trivial
    · exact ih rfl resultEq event later

def Owned (directory : Fd) (lease : Nat) (state : ResourceState) : Prop :=
  state.descriptors directory = some lease ∧ state.retired lease = false

theorem Owned.advance (directory : Fd) (lease : Nat) (before after : ResourceState)
    (initial : Owned directory lease before) (frame : ResourceAdvance [directory] before after) :
    Owned directory lease after :=
  ⟨(frame.descriptors directory (by simp)).trans initial.1,
    frame.active directory lease (by simp) initial.1 initial.2⟩

theorem observed_allowed_frames
    (io : MonadSemantics IO ResourceState) (child : IO.Process.Child PipedConfig)
    (directory : Fd) (lease : Nat) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation))
    (leaf : ∀ {value} (operation : StartupEffects.Operation directory name child.pid value) before after result,
      Allowed ⟨value, operation, result⟩ → Owned directory lease before →
      io.execute (StartupEffects.invoke child directory name stdout stderr rootExit operation) before result after →
        ResourceAdvance [directory] before after)
    (before after : ResourceState) (trace : List (Event (StartupEffects.Operation directory name child.pid)))
    (initial : Owned directory lease before) (allowed : ∀ event ∈ trace, Allowed event)
    (observed : Observes (fun before operation result after =>
      io.execute (StartupEffects.invoke child directory name stdout stderr rootExit operation) before result after)
      before trace after) : ResourceAdvance [directory] before after := by
  induction observed with
  | nil => exact ResourceAdvance.refl [directory] _
  | cons invoked observed ih =>
    have frame := leaf _ _ _ _ (allowed _ (by simp)) initial invoked
    exact frame.trans [directory] _ _ _
      (ih (initial.advance directory lease _ _ frame) (fun event member => allowed event (by simp [member])))

structure Control (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (tasks : TaskEffects.Boundary base io)
    (directory : Fd) (lease : Nat)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) where
  runtime : Machine.LoopBoundary io
  prefixRuntime : Machine.PrefixLoopBoundary io partialIO
  lifted : BaseLiftBoundary base io
  exceptions : ExceptionBoundary IO io
  catching : CatchBoundary IO io
  prefixCatch : PrefixCatchBoundary IO io partialIO exceptions
  waits : TaskFrameBoundary base
  status : TaskStatusFrames base [directory]
  stdoutBorrow : WorkerBorrow base io tasks stdout directory lease
  stderrBorrow : WorkerBorrow base io tasks stderr directory lease
  nativePump : PumpPrefixBoundary io partialIO [directory]
  stdoutCallbacks : CallbackPrefixBoundary io partialIO [directory]
    stdoutBorrow.sink stdoutBorrow.endAction stdoutBorrow.contain
  stderrCallbacks : CallbackPrefixBoundary io partialIO [directory]
    stderrBorrow.sink stderrBorrow.endAction stderrBorrow.contain
  roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io
  rootFrames : LockedFrames io roots [directory]
  polling : PollFrames io [directory]
  clocks : ClockFrames base [directory]
  files : LaunchResources.NativeBoundary io
  allocation : AllocationFrames io
  reads : ReadFrames io [directory]

theorem allowed_operation_preserves (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io) (child : IO.Process.Child PipedConfig)
    (directory : Fd) (lease : Nat) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation))
    (control : Control base io partialIO tasks directory lease stdout stderr)
    (operation : StartupEffects.Operation directory name child.pid value)
    (before after : ResourceState) (result : value)
    (allowed : Allowed ⟨value, operation, result⟩) (initial : Owned directory lease before)
    (execution : io.execute (StartupEffects.invoke child directory name stdout stderr rootExit operation) before result after) :
    ResourceAdvance [directory] before after := by
  cases operation with
  | pumpError stream =>
    change result = none at allowed
    subst result
    cases stream with
    | stdout =>
      exact finished_error_preserves_borrow base io control.lifted partialIO control.prefixRuntime
        control.exceptions control.prefixCatch tasks control.waits stdout directory lease control.stdoutBorrow control.status
        control.nativePump control.stdoutCallbacks before after initial.1 execution
    | stderr =>
      exact finished_error_preserves_borrow base io control.lifted partialIO control.prefixRuntime
        control.exceptions control.prefixCatch tasks control.waits stderr directory lease control.stderrBorrow control.status
        control.nativePump control.stderrCallbacks before after initial.1 execution
  | poll =>
    change result = .ok none at allowed
    subst result
    exact poll_none_preserves_owned io control.catching control.roots [directory] control.polling control.rootFrames
      child rootExit before after execution
  | ready =>
    obtain ⟨ready, positive⟩ := allowed
    exact ready_check_preserves_owned io control.runtime control.files control.allocation [directory] control.reads
      directory name child.pid before after ready result
      (fun descriptor member => by
        have same : descriptor = directory := by simpa using member
        subst descriptor
        exact ⟨lease, initial⟩) execution positive
  | clock => exact control.clocks.clock (control.lifted.lift_inv execution)
  | sleep => exact control.clocks.sleep (control.lifted.lift_inv execution)
  | raise error => cases result

theorem startup_retains_directory_at_read (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io) (child : IO.Process.Child PipedConfig)
    (directory : Fd) (lease : Nat) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (control : Control base io partialIO tasks directory lease stdout stderr)
    (before after : ResourceState) (ready : ReadyEffects.Accepted directory name child.pid)
    (initial : Owned directory lease before)
    (execution : io.execute (StartupEffects.awaitReady child directory name stdout stderr rootExit timeout)
      before (.ok ready) after) :
    ∃ readAt checked, ResourceAdvance [directory] before readAt ∧
      Owned directory lease readAt ∧
      io.execute (ReadyEffects.checked directory name child.pid) readAt checked after ∧ checked.val = .ok true := by
  obtain ⟨timedAt, now, timed, awaited⟩ := io.bind_inv execution
  have firstFrame := control.clocks.clock (control.lifted.lift_inv timed)
  have initial := initial.advance directory lease before timedAt firstFrame
  obtain ⟨projectedAt, checked, ran, returned⟩ := io.bind_inv awaited
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases unchanged
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io control.runtime
    (fun before operation result after => io.execute (StartupEffects.invoke child directory name stdout stderr rootExit operation) before result after)
    (StartupEffects.machine directory name child.pid (now + timeout * 1_000_000) timeout)
    (StartupEffects.invoke child directory name stdout stderr rootExit) (fun ran => ran)
    () timedAt after checked ran
  rw [← same] at followed
  have allowed := startup_success_allowed directory name child.pid _ timeout trace ready followed
  obtain ⟨preceding, positive, ready, traceEq⟩ := startup_success_suffix directory name child.pid _ timeout trace ready followed
  rw [traceEq] at observed allowed
  obtain ⟨readAt, precedingObserved, read⟩ := observed.split
  cases read with
  | cons read done =>
    cases done
    have frame := observed_allowed_frames io child directory lease name stdout stderr rootExit
      (allowed_operation_preserves base io partialIO tasks child directory lease name stdout stderr rootExit control)
      timedAt readAt preceding initial
      (fun event member => allowed event (List.mem_append_left _ member)) precedingObserved
    exact ⟨readAt, positive, firstFrame.trans [directory] _ _ _ frame,
      initial.advance directory lease timedAt readAt frame, read, ready⟩

theorem startup_authenticates_original_directory (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io) (child : IO.Process.Child PipedConfig)
    (directory : Fd) (directoryLease : Nat) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (control : Control base io partialIO tasks directory directoryLease stdout stderr)
    (view : Readiness.FileView ResourceState) (files : Readiness.NativeBoundary io view)
    (sameDescriptors : ∀ state descriptor, view.descriptor state descriptor = state.descriptors descriptor)
    (before after : ResourceState) (ready : ReadyEffects.Accepted directory name child.pid)
    (initial : Owned directory directoryLease before)
    (execution : io.execute (StartupEffects.awaitReady child directory name stdout stderr rootExit timeout)
      before (.ok ready) after) :
    ∃ readAt lease statAt ownerAt payload,
      ResourceAdvance [directory] before readAt ∧
      view.entry readAt directoryLease name = some (view.identity lease) ∧
      (view.metadata statAt lease).identity = view.identity lease ∧
      PrivateInputEffects.Authenticated (view.metadata statAt lease) (view.effectiveOwner ownerAt) (UInt64.ofNat 128) = true ∧
      view.consumed after lease = payload ∧ parseReadyPayload payload child.pid = .ok () ∧ view.retired after lease = true := by
  obtain ⟨readAt, checked, frame, owned, read, positive⟩ := startup_retains_directory_at_read base io partialIO tasks
    child directory directoryLease name stdout stderr rootExit timeout control before after ready initial execution
  obtain ⟨lease, statAt, ownerAt, payload, named, identity, authenticated, consumed, parsed, retired⟩ :=
    Readiness.checked_authenticates_native_file io control.runtime view files directory directoryLease name child.pid
      readAt after checked read positive ((sameDescriptors readAt directory).trans owned.1)
  exact ⟨readAt, lease, statAt, ownerAt, payload, frame, named, identity, authenticated, consumed, parsed, retired⟩

theorem advance_state_preserves_owned (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Model.Managed.State ResourceState io) (owned : List Fd)
    (frames : LockedFrames io memory owned) (mutex : Std.Mutex Model.Managed.State)
    (command : Model.Managed.Command) (before after : ResourceState) (result : Except Error Unit)
    (execution : io.execute (StateEffects.advance mutex command) before result after) :
    ResourceAdvance owned before after := by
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
  exact (frames.enter mutex before first entered).trans owned _ _ _ (frames.leave mutex first after left)

theorem post_spawn_source_steps (io : MonadSemantics IO world) (owner : LaunchCleanupOwner) (launcher : Launcher)
    (child : IO.Process.Child PipedConfig) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) (handle : Handle)
    (execution : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    owner.SupervisorCell (fun supervisor => owner.StartupControl (fun directory roots =>
      ∃ (startupBefore startupAfter gateBefore gateAfter : world) (timeout : Nat)
        (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
        (registrar : Guard.Registration.Registrar) (registration : Guard.Registration.Registration),
        io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) startupBefore ∧
        io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout)
          startupBefore (.ok ready) startupAfter ∧
        io.execute (StateEffects.advance supervisor .readyPidMatched) startupAfter (.ok ()) gateBefore ∧
        GateEffects.Runs io registrar child owner directory name ready group gateBefore registration gateAfter ∧
        registrar.client = launcher.client ∧ handle.LaunchedFrom owner registration stdout stderr)) := by
  obtain ⟨spec, execution⟩ := execution
  obtain ⟨advancedAt, advanced, advancedRan, continued⟩ := io.bind_inv execution
  cases advanced with
  | error error =>
    obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
    cases (io.pure_inv impossible).1
  | ok advanced =>
    cases advanced
    obtain ⟨startupAt, startup, awaited, continued⟩ := io.bind_inv continued
    cases startup with
    | error error =>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
      cases (io.pure_inv impossible).1
    | ok ready =>
      obtain ⟨matchedAt, matched, matchedRan, continued⟩ := io.bind_inv continued
      cases matched with
      | error error =>
        obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
        cases (io.pure_inv impossible).1
      | ok matched =>
        cases matched
        dsimp only at continued
        split at continued
        · obtain ⟨gatedAt, gated, gateRan, continued⟩ := io.bind_inv continued
          split at continued
          · cases (io.pure_inv continued).1
          · rename_i registration released
            obtain ⟨allocatedAt, operation, allocated, returned⟩ := io.bind_inv continued
            obtain ⟨same, unchanged⟩ := io.pure_inv returned
            cases same
            exact ⟨advancedAt, startupAt, matchedAt, gatedAt, _, ready, _, _, registration,
              advancedRan, awaited, matchedRan, ⟨gated, gateRan, released⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases (io.pure_inv continued).1

theorem post_spawn_authenticates_original_directory (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (tasks : TaskEffects.Boundary base io) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (directoryLease : Nat) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (control : owner.StartupControl (fun directory _ => Nonempty (Control base io partialIO tasks directory directoryLease stdout stderr)))
    (supervisor : Memory.Boundary Model.Managed.State ResourceState io)
    (supervisorFrames : owner.StartupControl (fun directory _ => LockedFrames io supervisor [directory]))
    (view : Readiness.FileView ResourceState) (files : Readiness.NativeBoundary io view)
    (sameDescriptors : ∀ state descriptor, view.descriptor state descriptor = state.descriptors descriptor)
    (before after : ResourceState) (handle : Handle)
    (initial : owner.StartupControl (fun directory _ => Owned directory directoryLease before))
    (execution : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    owner.StartupControl (fun directory _ =>
      ∃ (readAt startupAfter gateBefore gateAfter : ResourceState)
        (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
        (registrar : Guard.Registration.Registrar) (registration : Guard.Registration.Registration)
        (lease : Nat) (statAt ownerAt : ResourceState) (payload : ByteArray),
        ResourceAdvance [directory] before readAt ∧
        view.entry readAt directoryLease name = some (view.identity lease) ∧
        (view.metadata statAt lease).identity = view.identity lease ∧
        PrivateInputEffects.Authenticated (view.metadata statAt lease) (view.effectiveOwner ownerAt) (UInt64.ofNat 128) = true ∧
        view.consumed startupAfter lease = payload ∧ parseReadyPayload payload child.pid = .ok () ∧
        view.retired startupAfter lease = true ∧
        GateEffects.Runs io registrar child owner directory name ready group gateBefore registration gateAfter ∧
        registrar.client = launcher.client ∧ handle.LaunchedFrom owner registration stdout stderr) := by
  obtain ⟨control⟩ := control
  obtain ⟨startupBefore, startupAfter, gateBefore, gateAfter, timeout, ready, group, registrar, registration,
    advanced, awaited, matched, gated, client, launched⟩ := post_spawn_source_steps io owner launcher child name stdout stderr
      before after handle execution
  have frame := advance_state_preserves_owned io supervisor _ supervisorFrames _ .childSpawned before startupBefore (.ok ()) advanced
  have owned := initial.advance _ directoryLease before startupBefore frame
  obtain ⟨readAt, lease, statAt, ownerAt, payload, prefixFrame, named, identity, authenticated, consumed, parsed, retired⟩ :=
    startup_authenticates_original_directory base io partialIO tasks child _ directoryLease name stdout stderr _ timeout
      control view files sameDescriptors startupBefore startupAfter ready owned awaited
  exact ⟨readAt, startupAfter, gateBefore, gateAfter, ready, group, registrar, registration, lease, statAt, ownerAt, payload,
    frame.trans _ _ _ _ prefixFrame, named, identity, authenticated, consumed, parsed, retired, gated, client, launched⟩

def OriginStartFrames (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (scheduler : TaskEffects.StartBoundary base io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (stream : OutputStream)
    (worker : PumpEffects.Worker stream) (before after : ResourceState) : Prop :=
  owner.StartupControl (fun directory _ => owner.PumpCell stream (fun log destination =>
    ∀ sink endAction contain,
      io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
        WorkerStartControl base io partialIO scheduler [directory] stream sink endAction contain destination))

theorem worker_origins_retain_directory (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before between after : ResourceState) (initial : LiveLocalDescriptors owner before)
    (stdoutOrigin : WorkerOriginAt base io tasks references owner child .stdout stdout before between)
    (stderrOrigin : WorkerOriginAt base io tasks references owner child .stderr stderr between after)
    (stdoutFrames : OriginStartFrames base io partialIO scheduler owner child .stdout stdout before between)
    (stderrFrames : OriginStartFrames base io partialIO scheduler owner child .stderr stderr between after) :
    owner.StartupControl (fun directory _ => ∃ lease,
      Owned directory lease before ∧ ResourceAdvance [directory] before after ∧ Owned directory lease after) := by
  obtain ⟨stdoutSink, stdoutEnd, stdoutContain, _, _, _, _, _, stdoutRan⟩ := stdoutOrigin
  obtain ⟨stderrSink, stderrEnd, stderrContain, _, _, _, _, _, stderrRan⟩ := stderrOrigin
  have outControl := stdoutFrames stdoutSink stdoutEnd stdoutContain stdoutRan
  have errControl := stderrFrames stderrSink stderrEnd stderrContain stderrRan
  obtain ⟨lease, bound, active⟩ := initial.1 owner.resources.runtimeDirectory.descriptor (by simp)
  have firstFrame := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
    _ outControl.administrative outControl.native child .stdout _ stdoutSink stdoutEnd stdoutContain outControl.callbacks
    (by simpa only [List.mem_singleton] using Ne.symm initial.2.1)
    _ outControl.publication before between stdout stdoutRan
  have lastFrame := start_published_preserves_other_descriptors base io lifted partialIO runtime exceptions catching scheduler
    _ errControl.administrative errControl.native child .stderr _ stderrSink stderrEnd stderrContain errControl.callbacks
    (by simpa only [List.mem_singleton] using Ne.symm initial.2.2.1)
    _ errControl.publication between after stderr stderrRan
  have frame := firstFrame.trans _ _ _ _ lastFrame
  exact ⟨lease, ⟨bound, active⟩, frame, (show Owned _ lease before from ⟨bound, active⟩).advance _ lease _ _ frame⟩

theorem launch_source_initializes_startup_directory (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (runtime : Machine.LoopBoundary io) (partialIO : PrefixSemantics IO io)
    (prefixRuntime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (files : LaunchResources.NativeBoundary io) (allocation : AllocationFrames io)
    (preparation : ∀ owner, LocalPreparationBoundary io owner)
    (publication : ∀ owner, LocalPublicationBoundary io memory owner)
    (starts : ∀ owner child stream worker before after,
      WorkerOriginAt base io tasks references owner child stream worker before after →
        OriginStartFrames base io partialIO scheduler owner child stream worker before after)
    (launcher : Launcher) (handle : Handle)
    (source : LaunchSource base io tasks memory references launcher handle) :
    ∃ (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (name : String)
      (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
      (before after : ResourceState) (lease : Nat),
      owner.StartupControl (fun directory _ => Owned directory lease before) ∧
      owner.CompletesPostSpawn io launcher child name stdout stderr before handle after := by
  obtain ⟨child, name, owner, stdout, stderr, registration, coreBefore, spawnedAt, stdoutBefore, stderrBefore, completedBefore,
    spawned, created, birth, published, cells, stdoutOrigin, stderrOrigin, ⟨completedAfter, completed⟩, startup, launched⟩ := source
  have born := before_spawn_retains_local_descriptors io runtime files allocation owner (preparation owner)
    child coreBefore spawnedAt birth
  have initialized := before_workers_retains_local_descriptors io memory owner (publication owner) child
    spawnedAt stdoutBefore born published
  obtain ⟨lease, _, _, owned⟩ := worker_origins_retain_directory base io lifted partialIO prefixRuntime exceptions catching
    scheduler tasks references owner child stdout stderr stdoutBefore stderrBefore completedBefore initialized
    stdoutOrigin stderrOrigin (starts owner child .stdout stdout stdoutBefore stderrBefore stdoutOrigin)
    (starts owner child .stderr stderr stderrBefore completedBefore stderrOrigin)
  exact ⟨owner, child, name, stdout, stderr, completedBefore, completedAfter, lease, owned, completed⟩

theorem launch_initializes_startup_directory (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (runtime : Machine.LoopBoundary io) (partialIO : PrefixSemantics IO io)
    (prefixRuntime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (prefixCatch : PrefixCatchBoundary IO io partialIO exceptions)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (scheduler : TaskEffects.StartBoundary base io partialIO) (tasks : TaskEffects.Boundary base io)
    (memory : (cell : Type) → Memory.Boundary cell ResourceState io)
    (references : (cell : Type) → Memory.RefBoundary cell ResourceState io)
    (mutexAllocation : ∀ cell, Memory.AllocationBoundary cell ResourceState io (memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell ResourceState io (references cell))
    (files : LaunchResources.NativeBoundary io) (allocation : AllocationFrames io)
    (preparation : ∀ owner, LocalPreparationBoundary io owner)
    (publication : ∀ owner, LocalPublicationBoundary io memory owner)
    (starts : ∀ owner child stream worker before after,
      WorkerOriginAt base io tasks references owner child stream worker before after →
        OriginStartFrames base io partialIO scheduler owner child stream worker before after)
    (launcher : Launcher) (spec : Spec) (before after : ResourceState) (handle : Handle)
    (execution : io.execute (launcher.launch spec) before (.ok handle) after) :
    ∃ (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (name : String)
      (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
      (startupBefore completedAfter : ResourceState) (lease : Nat),
      owner.StartupControl (fun directory _ => Owned directory lease startupBefore) ∧
      owner.CompletesPostSpawn io launcher child name stdout stderr startupBefore handle completedAfter := by
  have source := launch_success_has_native_origins base io runtime lifted tasks catching throwing memory references
    mutexAllocation refAllocation launcher spec before after handle execution
  exact launch_source_initializes_startup_directory base io lifted runtime partialIO prefixRuntime exceptions prefixCatch
    scheduler tasks memory references files allocation preparation publication starts launcher handle source

end Process.StartupResources
