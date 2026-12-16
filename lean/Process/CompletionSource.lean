module

public import Process.Managed
public import Process.Memory
public import Process.Settlement
public import Process.ChildRetirement
public import Process.RegistrationEpoch
import all Process.Managed
import all Process.Settlement
import all Process.ChildRetirement

public section

namespace Process.CompletionSource

open Process.Effect Process.Managed

def FreshMutex (memory : Memory.Boundary cell world io) (mutex : Std.Mutex cell) (value : cell) : Prop :=
  ∃ before after, memory.contents mutex after value ∧ ∀ previous, ¬ memory.contents mutex before previous

def FreshRef (memory : Memory.RefBoundary cell world io) (reference : IO.Ref cell) (value : cell) : Prop :=
  ∃ before after, memory.contents reference after value ∧ ∀ previous, ¬ memory.contents reference before previous

def InitialCellFacts (io : MonadSemantics IO world)
    (memory : (cell : Type) → Memory.Boundary cell world io)
    (references : (cell : Type) → Memory.RefBoundary cell world io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) : Prop :=
  owner.ChildCell (fun mutex => FreshMutex (memory _) mutex none ∧
    ∃ publishedAt, (memory _).contents mutex publishedAt (some (.piped child))) ∧
  owner.ChildReleaseControl (fun _ release _ _ => FreshMutex (memory _) release none) ∧
  owner.RootControl (fun roots _ => FreshMutex (memory _) roots none) ∧
  owner.CompletionCell (fun completion => FreshMutex (memory _) completion none) ∧
  owner.RuntimeControl (fun _ _ _ state => FreshMutex (memory _) state .owned) ∧
  owner.WorkerCells (fun stdout stderr => FreshRef (references _) stdout none ∧ FreshRef (references _) stderr none) ∧
  owner.LocalCustodyCell (fun cell custody initial => FreshRef (references cell) custody initial) ∧
  owner.TargetControl (fun cell target initial => FreshMutex (memory cell) target initial)

theorem initialized_cells_have_initial_contents (io : MonadSemantics IO world)
    (memory : (cell : Type) → Memory.Boundary cell world io)
    (references : (cell : Type) → Memory.RefBoundary cell world io)
    (allocation : ∀ cell, Memory.AllocationBoundary cell world io (memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell world io (references cell))
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (spawnedAt publishedAt : world)
    (source : owner.InitializedCells io child spawnedAt publishedAt) :
    InitialCellFacts io memory references owner child := by
  obtain ⟨allocatedChild, published, allocatedRelease, allocatedRoot, allocatedCompletion, allocatedDirectory,
    allocatedStdout, allocatedStderr, allocatedCustody, _, allocatedTarget, _⟩ := source
  have mutexFresh : ∀ {cell : Type} {initial : cell} {mutex : Std.Mutex cell},
      (∃ before after, io.execute (liftM (Std.Mutex.new initial)) before mutex after) → FreshMutex (memory cell) mutex initial := by
    intro cell initial mutex source
    obtain ⟨before, after, ran⟩ := source
    exact ⟨before, after, (allocation cell).initialized ran, (allocation cell).fresh ran⟩
  have referenceFresh : ∀ {cell : Type} {initial : cell} {reference : IO.Ref cell},
      (∃ before after, io.execute (IO.mkRef initial) before reference after) → FreshRef (references cell) reference initial := by
    intro cell initial reference source
    obtain ⟨before, after, ran⟩ := source
    exact ⟨before, after, (refAllocation cell).initialized ran, (refAllocation cell).fresh ran⟩
  obtain ⟨first, last, initial, final, _, _, _, contents, written⟩ := (memory _).lock_inv published
  have values := (memory _).set_inv written
  have same := congrArg Prod.snd values
  dsimp only at same
  rw [same] at contents
  exact ⟨⟨mutexFresh allocatedChild, last, contents⟩, mutexFresh allocatedRelease, mutexFresh allocatedRoot,
    mutexFresh allocatedCompletion, mutexFresh allocatedDirectory,
    ⟨referenceFresh allocatedStdout, referenceFresh allocatedStderr⟩,
    referenceFresh allocatedCustody, mutexFresh allocatedTarget⟩

theorem starts_post_spawn_source (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig) (name : String)
    (before after : world) (handle : Handle)
    (execution : owner.StartsPostSpawn io launcher child name before handle after) :
    ∃ stdoutBefore stderrBefore completedBefore stdout stderr stdoutSink stdoutEnd stderrSink contain,
      owner.ActivatesTarget io child before stdoutBefore ∧
      owner.ContainmentAction (fun action => contain = action) ∧
      owner.PumpCell .stdout (fun log destination => io.execute
        (PumpEffects.startPublished child .stdout log stdoutSink stdoutEnd contain destination)
        stdoutBefore stdout stderrBefore) ∧
      owner.PumpCell .stderr (fun log destination => io.execute
        (PumpEffects.startPublished child .stderr log stderrSink none contain destination)
        stderrBefore stderr completedBefore) ∧
      owner.CompletesPostSpawn io launcher child name stdout stderr completedBefore handle after := by
  obtain ⟨spec, execution⟩ := execution
  obtain ⟨stdoutBefore, targeted, targetedRan, continued⟩ := io.bind_inv execution
  cases targeted
  obtain ⟨stderrBefore, stdout, startedOut, continued⟩ := io.bind_inv continued
  obtain ⟨completedBefore, stderr, startedErr, continued⟩ := io.bind_inv continued
  exact ⟨stdoutBefore, stderrBefore, completedBefore, stdout, stderr, _, _, _, _, targetedRan, rfl, startedOut, startedErr, spec, continued⟩

theorem launch_success_core (io : MonadSemantics IO world) (catching : CatchBoundary IO io)
    (launcher : Launcher) (spec : Spec) (before after : world) (handle : Handle)
    (execution : io.execute (launcher.launch spec) before (.ok handle) after) :
    ∃ (allocatedBefore coreBefore : world) (retained : IO.Ref (Option LaunchCleanupOwner)),
      io.execute (IO.mkRef (none : Option LaunchCleanupOwner)) allocatedBefore retained coreBefore ∧
      launcher.LaunchesCore io retained coreBefore handle after := by
  obtain ⟨validatedAt, validated, _, continued⟩ := io.bind_inv execution
  cases validated with
  | error error => cases (io.pure_inv continued).1
  | ok validated =>
    obtain ⟨coreBefore, retained, allocated, continued⟩ := io.bind_inv continued
    rcases catching.catch_inv continued with original | ⟨failedAt, exception, handled⟩
    · exact ⟨validatedAt, coreBefore, retained, allocated, validated, original⟩
    · obtain ⟨readAt, found, _, continued⟩ := io.bind_inv handled
      cases found with
      | none => cases (io.pure_inv continued).1
      | some owner =>
        obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
        obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
        cases (io.pure_inv returned).1

theorem launch_core_starts_post_spawn (io : MonadSemantics IO world) (catching : CatchBoundary IO io)
    (launcher : Launcher) (retained : IO.Ref (Option LaunchCleanupOwner))
    (before after : world) (handle : Handle)
    (execution : launcher.LaunchesCore io retained before handle after) :
    ∃ (spawnBefore spawnAfter storedBefore startedBefore : world) (arguments : IO.Process.SpawnArgs)
      (child : IO.Process.Child PipedConfig) (name : String) (owner : LaunchCleanupOwner),
      io.execute (IO.Process.spawn {arguments with stdin := .piped, stdout := .piped, stderr := .piped}) spawnBefore child spawnAfter ∧
      io.execute (retained.set (some owner)) storedBefore () startedBefore ∧
      owner.StartsPostSpawn io launcher child name startedBefore handle after ∧
      owner.CreatedResources io ∧
      owner.BeforeSpawn io child before spawnAfter ∧
      owner.InitializedCells io child spawnAfter storedBefore := by
  obtain ⟨spec, execution⟩ := execution
  obtain ⟨directoryAt, directory, directoryRan, continued⟩ := io.bind_inv execution
  cases directory with
  | error error => cases (io.pure_inv continued).1
  | ok directory =>
    obtain ⟨logsAt, logs, logsRan, continued⟩ := io.bind_inv continued
    cases logs with
    | error error =>
      obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
      cases (io.pure_inv returned).1
    | ok logs =>
      have logSources : ∃ stdoutAt,
          io.execute (openSecureLog "stdout log" spec.stdoutLog) directoryAt (.ok logs.stdout) stdoutAt ∧
          io.execute (openSecureLog "stderr log" spec.stderrLog) stdoutAt (.ok logs.stderr) logsAt := by
        obtain ⟨stdoutAt, stdout, stdoutRan, returnedLogs⟩ := io.bind_inv logsRan
        cases stdout with
        | error error => cases (io.pure_inv returnedLogs).1
        | ok stdout =>
          obtain ⟨stderrAt, stderr, stderrRan, returnedLogs⟩ := io.bind_inv returnedLogs
          cases stderr with
          | error error =>
            obtain ⟨_, _, _, returnedLogs⟩ := io.bind_inv returnedLogs
            cases (io.pure_inv returnedLogs).1
          | ok stderr =>
            obtain ⟨same, unchanged⟩ := io.pure_inv returnedLogs
            cases same
            cases unchanged
            exact ⟨stdoutAt, stdoutRan, stderrRan⟩
      obtain ⟨stdoutOpenedAt, stdoutOpened, stderrOpened⟩ := logSources
      obtain ⟨namedAt, name, nameRan, continued⟩ := io.bind_inv continued
      cases name with
      | error error =>
        obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
        obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
        obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
        cases (io.pure_inv returned).1
      | ok name =>
        obtain ⟨environmentAt, environment, environmentRan, continued⟩ := io.bind_inv continued
        cases environment with
        | error error =>
          obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
          obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
          obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
          cases (io.pure_inv returned).1
        | ok environment =>
          have environmentNative : io.execute Std.Internal.UV.System.osEnviron namedAt environment environmentAt := by
            have action := catch_error_success io catching _ (fun error => error) namedAt environmentAt environment environmentRan
            obtain ⟨nativeAfter, value, native, returned⟩ := io.bind_inv action
            obtain ⟨same, unchanged⟩ := io.pure_inv returned
            cases same
            cases unchanged
            exact native
          obtain ⟨supervisorAt, supervisor, allocatedSupervisor, continued⟩ := io.bind_inv continued
          obtain ⟨targetAt, target, allocatedTarget, continued⟩ := io.bind_inv continued
          obtain ⟨directoryCellAt, directoryCell, allocatedDirectory, continued⟩ := io.bind_inv continued
          obtain ⟨stdoutAt, stdout, allocatedStdout, continued⟩ := io.bind_inv continued
          obtain ⟨stderrAt, stderr, allocatedStderr, continued⟩ := io.bind_inv continued
          obtain ⟨custodyAt, custody, allocatedCustody, continued⟩ := io.bind_inv continued
          obtain ⟨containmentAt, containment, allocatedContainment, continued⟩ := io.bind_inv continued
          obtain ⟨childAt, childCell, allocatedChild, continued⟩ := io.bind_inv continued
          obtain ⟨releaseAt, release, allocatedRelease, continued⟩ := io.bind_inv continued
          obtain ⟨rootAt, root, allocatedRoot, continued⟩ := io.bind_inv continued
          obtain ⟨spawnBefore, completion, allocatedCompletion, continued⟩ := io.bind_inv continued
          obtain ⟨spawnAfter, spawned, spawnedRan, continued⟩ := io.bind_inv continued
          cases spawned with
          | error error =>
            obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
            obtain ⟨_, _, _, continued⟩ := io.bind_inv continued
            obtain ⟨_, _, _, returned⟩ := io.bind_inv continued
            cases (io.pure_inv returned).1
          | ok child =>
            obtain ⟨storedBefore, _, publishedChild, continued⟩ := io.bind_inv continued
            obtain ⟨startedBefore, stored, storedRan, continued⟩ := io.bind_inv continued
            cases stored
            obtain ⟨completedAt, completed, completedRan, returned⟩ := io.bind_inv continued
            cases completed with
            | error error =>
              obtain ⟨_, _, _, returned⟩ := io.bind_inv returned
              cases (io.pure_inv returned).1
            | ok returnedHandle =>
              obtain ⟨same, unchanged⟩ := io.pure_inv returned
              cases same
              cases unchanged
              rcases catching.catch_inv completedRan with completed | ⟨failedAt, exception, handled⟩
              · have spawnAction := catch_error_success io catching _ (fun error => error) spawnBefore spawnAfter child spawnedRan
                obtain ⟨actualAfter, actualChild, actualSpawn, returned⟩ := io.bind_inv spawnAction
                obtain ⟨sameChild, unchanged⟩ := io.pure_inv returned
                cases sameChild
                cases unchanged
                exact ⟨spawnBefore, spawnAfter, storedBefore, startedBefore,
                  {cmd := _, args := _, cwd := _, env := _, inheritEnv := _, setsid := _,
                    stdin := .piped, stdout := .piped, stderr := .piped}, child, name, _,
                  actualSpawn, storedRan, ⟨spec, completed⟩,
                  ⟨before, logsAt, _, _, _, directoryAt, stdoutOpenedAt, directoryRan, stdoutOpened, stderrOpened⟩,
                  ⟨logsAt, namedAt, environmentAt, spawnBefore, environment,
                    {cmd := _, args := _, cwd := _, env := _, inheritEnv := _, setsid := _,
                      stdin := .piped, stdout := .piped, stderr := .piped},
                    ⟨_, _, _, directoryAt, stdoutOpenedAt, directoryRan, stdoutOpened, stderrOpened⟩,
                    nameRan, environmentNative,
                    ⟨supervisorAt, targetAt, directoryCellAt, stdoutAt, stderrAt, custodyAt, containmentAt,
                      childAt, releaseAt, rootAt, allocatedSupervisor, allocatedTarget, allocatedDirectory,
                      allocatedStdout, allocatedStderr, allocatedCustody, allocatedContainment, allocatedChild,
                      allocatedRelease, allocatedRoot, allocatedCompletion⟩, actualSpawn⟩,
                  ⟨containmentAt, childAt, allocatedChild⟩, publishedChild,
                  ⟨childAt, releaseAt, allocatedRelease⟩, ⟨releaseAt, rootAt, allocatedRoot⟩,
                  ⟨rootAt, spawnBefore, allocatedCompletion⟩, ⟨targetAt, directoryCellAt, allocatedDirectory⟩,
                  ⟨directoryCellAt, stdoutAt, allocatedStdout⟩, ⟨stdoutAt, stderrAt, allocatedStderr⟩,
                  ⟨stderrAt, custodyAt, allocatedCustody⟩, ⟨environmentAt, supervisorAt, allocatedSupervisor⟩,
                  ⟨supervisorAt, targetAt, allocatedTarget⟩, ⟨custodyAt, containmentAt, allocatedContainment⟩⟩
              · obtain ⟨_, _, _, returned⟩ := io.bind_inv handled
                cases (io.pure_inv returned).1

private theorem gate_fail_not_success (error : Error) (trace : List (Event GateEffects.Operation))
    (registration : Guard.Registration.Registration) :
    ¬ Executes (GateEffects.fail error) trace (.ok registration) := by
  intro execution
  cases execution with
  | call execution => cases execution

private theorem gate_abort_not_success (tentative : Guard.Registration.TentativeRegistration)
    (trace : List (Event GateEffects.Operation)) (registration : Guard.Registration.Registration) :
    ¬ Executes (GateEffects.abortInvalid tentative) trace (.ok registration) := by
  intro execution
  cases execution with
  | call execution =>
    rename_i tail aborted
    cases aborted with
    | error error => exact gate_fail_not_success _ _ _ execution
    | ok value =>
      cases value
      cases execution with
      | call execution => cases execution

private theorem gate_after_write_success (registration returned : Guard.Registration.Registration)
    (written : Except Error Unit) (trace : List (Event GateEffects.Operation))
    (execution : Executes (GateEffects.afterWrite registration written) trace (.ok returned)) :
    written = .ok () ∧ returned = registration ∧ trace =
      [⟨_, .advance .gateWriteAcknowledged, .ok ()⟩, ⟨_, .removeReady, .ok ()⟩] := by
  cases written with
  | error error => exact False.elim (gate_fail_not_success _ _ _ execution)
  | ok value =>
    cases value
    cases execution with
    | call execution =>
      rename_i tail advanced
      cases advanced with
      | error error => exact False.elim (gate_fail_not_success _ _ _ execution)
      | ok value =>
        cases value
        cases execution with
        | call execution =>
          rename_i tail removed
          cases removed with
          | error error => exact False.elim (gate_fail_not_success _ _ _ execution)
          | ok value =>
            cases value
            cases execution
            exact ⟨rfl, rfl, rfl⟩

private theorem gate_success_trace (registration returned : Guard.Registration.Registration)
    (trace : List (Event GateEffects.Operation))
    (execution : Executes (GateEffects.gate registration) trace (.ok returned)) :
    returned = registration ∧ trace =
      [⟨_, .advance .registerAcknowledged, .ok ()⟩, ⟨_, .writeGate registration, .ok ()⟩,
       ⟨_, .advance .gateWriteAcknowledged, .ok ()⟩, ⟨_, .removeReady, .ok ()⟩] := by
  cases execution with
  | call execution =>
    rename_i tail advanced
    cases advanced with
    | error error => exact False.elim (gate_fail_not_success _ _ _ execution)
    | ok value =>
      cases value
      cases execution with
      | call execution =>
        obtain ⟨written, same, rest⟩ := gate_after_write_success _ _ _ _ execution
        exact ⟨same, by rw [written, rest]⟩

theorem gate_program_success_trace (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGuard.ProcessGroupId)
    (trace : List (Event GateEffects.Operation)) (registration : Guard.Registration.Registration)
    (execution : Executes (GateEffects.program directory name pid ready group) trace (.ok registration)) :
    group.value = pid ∧ ∃ tentative, trace =
      [⟨_, .retainRegistering group, ()⟩, ⟨_, .prepare group, .ok tentative⟩,
       ⟨_, .retainTentative tentative, ()⟩, ⟨_, .getpgid pid, .ok pid⟩,
       ⟨_, .confirm tentative, .ok registration⟩, ⟨_, .retainGuarded registration, ()⟩,
       ⟨_, .advance .registerAcknowledged, .ok ()⟩,
       ⟨_, .writeGate registration, .ok ()⟩,
       ⟨_, .advance .gateWriteAcknowledged, .ok ()⟩, ⟨_, .removeReady, .ok ()⟩] := by
  unfold GateEffects.program at execution
  split at execution
  · cases execution
  · rename_i identity
    refine ⟨by simpa using identity, ?_⟩
    cases execution with
    | call execution =>
      rename_i tail retained
      cases retained
      cases execution with
      | call execution =>
        rename_i tail prepared
        cases prepared with
        | error error =>
          dsimp only at execution
          split at execution
          · cases execution with | call execution => cases execution
          · exact False.elim (gate_fail_not_success _ _ _ execution)
        | ok tentative =>
          cases execution with
          | call execution =>
            rename_i tail retained
            cases retained
            cases execution with
            | call execution =>
              rename_i tail observed
              cases observed with
              | error error => exact False.elim (gate_abort_not_success _ _ _ execution)
              | ok actual =>
                dsimp only at execution
                split at execution
                · exact False.elim (gate_abort_not_success _ _ _ execution)
                · rename_i same
                  have same : actual = pid := by simpa using same
                  subst actual
                  cases execution with
                  | call execution =>
                    rename_i tail confirmed
                    cases confirmed with
                    | error error => exact False.elim (gate_fail_not_success _ _ _ execution)
                    | ok returned =>
                      cases execution with
                      | call execution =>
                        rename_i tail retained
                        cases retained
                        obtain ⟨same, rest⟩ := gate_success_trace _ _ _ execution
                        subst registration
                        exact ⟨tentative, by rw [rest]⟩

theorem gate_io_provenance (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : ProcessGuard.Posix.Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
    (before after : world) (registration : Guard.Registration.Registration)
    (execution : GateEffects.Runs io registrar child owner directory name ready group before registration after) :
    group.value = child.pid ∧ ∃ prepareBefore prepareAfter confirmBefore confirmAfter tentative,
      io.execute (registrar.prepare group) prepareBefore (.ok tentative) prepareAfter ∧
      io.execute tentative.confirm confirmBefore (.ok registration) confirmAfter := by
  obtain ⟨checked, execution, success⟩ := execution
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun before operation result after => GateEffects.Invoked io registrar child owner name operation before result after)
    (GateEffects.invoke registrar child owner name) (fun ran => ran)
    (GateEffects.program directory name child.pid ready group) before after checked execution
  rw [success] at followed
  obtain ⟨identity, tentative, same⟩ := gate_program_success_trace directory name child.pid ready group trace registration followed
  rw [same] at observed
  cases observed with
  | cons retained observed =>
    cases observed with
    | cons prepared observed =>
      cases observed with
      | cons retained observed =>
        cases observed with
        | cons checked observed =>
          cases observed with
          | cons confirmed observed => exact ⟨identity, _, _, _, _, tentative, prepared, confirmed⟩

theorem gate_io_retains_initialized_authority (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State world io)
    (release : Memory.Boundary Guard.Registration.Registration.ReleaseCache world io)
    (allocation : Memory.AllocationBoundary Guard.Registration.Registration.ReleaseCache world io release)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : ProcessGuard.Posix.Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
    (before after : world) (registration : Guard.Registration.Registration)
    (execution : GateEffects.Runs io registrar child owner directory name ready group before registration after) :
    group.value = child.pid ∧ registration.processGroup = group ∧
      registration.ClientProperty (· = registrar.client) ∧
      ∃ allocatedFrom allocatedAt,
        registration.ReleaseCell (fun mutex => release.contents mutex allocatedAt none ∧
          ∀ previous, ¬ release.contents mutex allocatedFrom previous) := by
  obtain ⟨identity, prepareBefore, prepareAfter, confirmBefore, confirmAfter, tentative, prepared, confirmed⟩ :=
    gate_io_provenance io registrar child owner directory name ready group before after registration execution
  have same := RegistrationEpoch.confirm_preserves_authority io custody tentative registration confirmBefore confirmAfter confirmed
  obtain ⟨tokenEq, groupEq, custodyEq, releaseEq, clientEq⟩ := RegistrationEpoch.confirmed_resources tentative registration same
  obtain ⟨group, client, rest⟩ := RegistrationEpoch.prepare_allocates_before_register io catching throwing registrar group
    prepareBefore prepareAfter tentative prepared
  obtain ⟨allocatedFrom, allocatedAt, initialized⟩ := RegistrationEpoch.prepare_initializes_release_cache io catching throwing
    release allocation registrar _ prepareBefore prepareAfter tentative prepared
  exact ⟨identity, groupEq.trans group, (clientEq _).mpr client, allocatedFrom, allocatedAt, (releaseEq _).mpr initialized⟩

theorem startup_step_success (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (deadline timeout : Nat) (trace : List (Event (StartupEffects.Operation directory name pid)))
    (ready : ReadyEffects.Accepted directory name pid)
    (execution : Executes (StartupEffects.step directory name pid deadline timeout) trace (.inl (.ok ready))) :
    ∃ checked, checked.val = .ok true ∧ trace =
      [⟨_, .pumpError .stdout, none⟩, ⟨_, .pumpError .stderr, none⟩, ⟨_, .poll, .ok none⟩, ⟨_, .ready, checked⟩] := by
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
                    | true => cases execution; exact ⟨⟨.ok true, evidence⟩, rfl, rfl⟩
                    | false =>
                      cases execution with
                      | call execution =>
                        dsimp only at execution
                        split at execution
                        · cases execution
                        · cases execution with | call execution => cases execution

theorem startup_success_suffix (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (deadline timeout : Nat) (trace : List (Event (StartupEffects.Operation directory name pid)))
    (ready : ReadyEffects.Accepted directory name pid)
    (execution : (StartupEffects.machine directory name pid deadline timeout).Executes () trace (.ok ready)) :
    ∃ preceding checked, checked.val = .ok true ∧ trace = preceding ++ [⟨_, .ready, checked⟩] := by
  generalize stateEq : () = state at execution
  generalize resultEq : (Except.ok ready : StartupEffects.Result directory name pid) = result at execution
  induction execution with
  | done execution =>
    cases resultEq
    cases state
    obtain ⟨checked, ready, same⟩ := startup_step_success directory name pid deadline timeout _ _ execution
    exact ⟨[⟨_, .pumpError .stdout, none⟩, ⟨_, .pumpError .stderr, none⟩, ⟨_, .poll, .ok none⟩], checked, ready, same⟩
  | next execution remaining ih =>
    obtain ⟨preceding, checked, ready, same⟩ := ih (by cases ‹Unit›; rfl) resultEq
    exact ⟨_ ++ preceding, checked, ready, by rw [same, List.append_assoc]⟩

theorem startup_until_io_provenance (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (child : IO.Process.Child PipedConfig) (directory : ProcessGuard.Posix.Fd) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (deadline timeout : Nat)
    (before after : world) (ready : ReadyEffects.Accepted directory name child.pid)
    (execution : io.execute (StartupEffects.awaitUntil child directory name stdout stderr rootExit deadline timeout)
      before (.ok ready) after) :
    ∃ readAt checked, io.execute (ReadyEffects.checked directory name child.pid) readAt checked after ∧ checked.val = .ok true := by
  obtain ⟨projectedAt, checked, ran, returned⟩ := io.bind_inv execution
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases unchanged
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun before operation result after => io.execute (StartupEffects.invoke child directory name stdout stderr rootExit operation) before result after)
    (StartupEffects.machine directory name child.pid deadline timeout) (StartupEffects.invoke child directory name stdout stderr rootExit)
    (fun ran => ran) () before after checked ran
  rw [← same] at followed
  obtain ⟨preceding, checked, ready, same⟩ := startup_success_suffix directory name child.pid deadline timeout trace ready followed
  rw [same] at observed
  obtain ⟨readAt, _, read⟩ := observed.split
  cases read with
  | cons read done =>
    cases done
    exact ⟨readAt, checked, read, ready⟩

theorem startup_io_provenance (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (child : IO.Process.Child PipedConfig) (directory : ProcessGuard.Posix.Fd) (name : String)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (before after : world) (ready : ReadyEffects.Accepted directory name child.pid)
    (execution : io.execute (StartupEffects.awaitReady child directory name stdout stderr rootExit timeout)
      before (.ok ready) after) :
    ∃ readAt checked, io.execute (ReadyEffects.checked directory name child.pid) readAt checked after ∧ checked.val = .ok true := by
  obtain ⟨timedAt, now, _, awaited⟩ := io.bind_inv execution
  exact startup_until_io_provenance io runtime child directory name stdout stderr rootExit
    (now + timeout * 1_000_000) timeout timedAt after ready awaited

theorem post_spawn_source (io : MonadSemantics IO world) (owner : LaunchCleanupOwner) (launcher : Launcher)
    (child : IO.Process.Child PipedConfig) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) (handle : Handle)
    (execution : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    owner.StartupControl (fun directory roots =>
      ∃ (startupBefore startupAfter gateBefore gateAfter : world) (timeout : Nat)
        (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
        (registrar : Guard.Registration.Registrar) (registration : Guard.Registration.Registration),
        io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout)
          startupBefore (.ok ready) startupAfter ∧
        GateEffects.Runs io registrar child owner directory name ready group gateBefore registration gateAfter ∧
        registrar.client = launcher.client ∧
        handle.LaunchedFrom owner registration stdout stderr) := by
  obtain ⟨spec, execution⟩ := execution
  obtain ⟨advancedAt, advanced, _, continued⟩ := io.bind_inv execution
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
      obtain ⟨matchedAt, matched, _, continued⟩ := io.bind_inv continued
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
              awaited, ⟨gated, gateRan, released⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases (io.pure_inv continued).1

theorem await_step_success_suffix (deadline timeout : Nat)
    (trace : List (Event PumpEffects.AwaitEffects.Operation))
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : Executes (PumpEffects.AwaitEffects.step deadline timeout) trace
      (.inl (.ok (stdout, stderr)))) :
    ∃ preceding, trace = preceding ++ [⟨_, .join .stdout, .ok stdout⟩,
      ⟨_, .join .stderr, .ok stderr⟩] := by
  cases execution with
  | call execution =>
    rename_i rest stdoutDone
    cases execution with
    | call execution =>
      rename_i rest stderrDone
      dsimp only [PumpEffects.AwaitEffects.step] at execution
      split at execution
      · cases execution with
        | call execution =>
          rename_i rest resultOut
          cases execution with
          | call execution =>
            rename_i rest resultErr
            cases resultOut with
            | error error => cases execution
            | ok actualOut =>
              cases resultErr with
              | error error => cases execution
              | ok actualErr =>
                cases execution
                exact ⟨[⟨_, .finished .stdout, stdoutDone⟩,
                  ⟨_, .finished .stderr, stderrDone⟩], rfl⟩
      · cases execution with
        | call execution =>
          dsimp only at execution
          split at execution
          · cases execution
          · cases execution with | call execution => cases execution

theorem await_success_suffix (deadline timeout : Nat)
    (trace : List (Event PumpEffects.AwaitEffects.Operation))
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : (PumpEffects.AwaitEffects.machine deadline timeout).Executes () trace
      (.ok (stdout, stderr))) :
    ∃ preceding, trace = preceding ++ [⟨_, .join .stdout, .ok stdout⟩,
      ⟨_, .join .stderr, .ok stderr⟩] := by
  generalize stateEq : () = state at execution
  generalize resultEq : (Except.ok (stdout, stderr) : PumpEffects.AwaitEffects.Result) = result at execution
  induction execution with
  | done execution =>
    cases resultEq
    exact await_step_success_suffix deadline timeout _ stdout stderr execution
  | next execution continued ih =>
    obtain ⟨preceding, same⟩ := ih (by cases ‹Unit›; rfl) resultEq
    exact ⟨_ ++ preceding, by rw [same, List.append_assoc]⟩

/-- A timeout cannot substitute for either actual successful worker join. -/
theorem await_io_provenance (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (stdoutWorker : PumpEffects.Worker .stdout) (stderrWorker : PumpEffects.Worker .stderr)
    (deadline timeout : Nat) (before after : world)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : semantics.execute
      (PumpEffects.AwaitEffects.awaitUntil stdoutWorker stderrWorker deadline timeout)
      before (.ok (stdout, stderr)) after) :
    ∃ joinsBefore between,
      semantics.execute (PumpEffects.waitWorker stdoutWorker) joinsBefore (.ok stdout) between ∧
      semantics.execute (PumpEffects.waitWorker stderrWorker) between (.ok stderr) after := by
  obtain ⟨projectAt, checked, ran, returned⟩ := semantics.bind_inv execution
  obtain ⟨value, state⟩ := semantics.pure_inv returned
  cases state
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines semantics runtime
    (fun before operation result after => semantics.execute
      (PumpEffects.AwaitEffects.invoke stdoutWorker stderrWorker operation) before result after)
    (PumpEffects.AwaitEffects.machine deadline timeout)
    (PumpEffects.AwaitEffects.invoke stdoutWorker stderrWorker)
    (fun execution => execution) () before after checked ran
  rw [← value] at followed
  obtain ⟨preceding, same⟩ := await_success_suffix deadline timeout trace stdout stderr followed
  rw [same] at observed
  obtain ⟨joinsBefore, _, joins⟩ := Observes.split observed
  cases joins with
  | cons joinedOut joins =>
    cases joins with
    | cons joinedErr done =>
      cases done
      exact ⟨joinsBefore, _, joinedOut, joinedErr⟩

theorem await_workers_io_provenance (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics)
    (stdoutWorker : PumpEffects.Worker .stdout) (stderrWorker : PumpEffects.Worker .stderr)
    (timeout : Nat) (before after : world)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : semantics.execute (PumpEffects.awaitWorkers stdoutWorker stderrWorker timeout)
      before (.ok (stdout, stderr)) after) :
    ∃ joinsBefore between,
      semantics.execute (PumpEffects.waitWorker stdoutWorker) joinsBefore (.ok stdout) between ∧
      semantics.execute (PumpEffects.waitWorker stderrWorker) between (.ok stderr) after := by
  obtain ⟨timedAt, started, _, awaited⟩ := semantics.bind_inv execution
  exact await_io_provenance semantics runtime stdoutWorker stderrWorker
    (started + timeout * 1_000_000) timeout timedAt after stdout stderr awaited

/-- Actual retained-child settlement first observes the root, then retires that root's stdin. -/
theorem settled_child_provenance (semantics : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world)
    (result : Σ root : RootEffects.Observation, StdinEffects.Receipt root.pid)
    (execution : owner.SettlesChild semantics before (.ok result) after) :
    ∃ middle childResult,
      owner.ObservesRoot semantics before (.ok result.1) middle ∧
      owner.ReleasesChild semantics middle (.ok childResult) after ∧ childResult.1 = result.1.pid := by
  obtain ⟨middle, observed, observedExecution, continued⟩ := semantics.bind_inv execution
  cases observed with
  | error error => cases (semantics.pure_inv continued).1
  | ok root =>
      obtain ⟨closedAt, closed, closedExecution, returned⟩ := semantics.bind_inv continued
      cases closed with
      | error error => cases (semantics.pure_inv returned).1
      | ok child =>
          rcases child with ⟨pid, receipt⟩
          dsimp only at returned
          split at returned
          · rename_i same
            obtain ⟨value, state⟩ := semantics.pure_inv returned
            cases value
            cases state
            exact ⟨middle, ⟨pid, receipt⟩, observedExecution, closedExecution, same⟩
          · cases (semantics.pure_inv returned).1

/-- Every successful retained settlement comes from each actual cleanup action. -/
theorem settled_resources_provenance (semantics : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) (completion : LaunchCompletion)
    (execution : owner.SettlesResources semantics before (.ok completion) after) :
    ∃ childAfter custodyAfter pumpsAfter runtimeAfter childResult,
      owner.SettlesChild semantics before (.ok childResult) childAfter ∧
      owner.SettlesCustody semantics childAfter (.ok completion.custody) custodyAfter ∧
      owner.SettlesPumps semantics custodyAfter (.ok (completion.stdout, completion.stderr)) pumpsAfter ∧
      owner.ReleasesRuntime semantics pumpsAfter (.ok ()) runtimeAfter ∧
      owner.InactivatesTarget semantics runtimeAfter after ∧ childResult.1 = completion.root := by
  obtain ⟨childAfter, child, childExecution, continued⟩ := semantics.bind_inv execution
  obtain ⟨custodyAfter, custody, custodyExecution, continued⟩ := semantics.bind_inv continued
  obtain ⟨pumpsAfter, pumps, pumpsExecution, continued⟩ := semantics.bind_inv continued
  obtain ⟨runtimeAfter, runtime, runtimeExecution, continued⟩ := semantics.bind_inv continued
  obtain ⟨targetAfter, target, targetExecution, returned⟩ := semantics.bind_inv continued
  cases target
  cases custody with
  | error error => cases (semantics.pure_inv returned).1
  | ok custody =>
    cases child with
    | error error => cases (semantics.pure_inv returned).1
    | ok child =>
      rcases child with ⟨root, receipt⟩
      cases pumps with
      | error error => cases (semantics.pure_inv returned).1
      | ok pumps =>
        rcases pumps with ⟨stdout, stderr⟩
        dsimp only at returned
        split at returned
        · cases (semantics.pure_inv returned).1
        · rename_i runtimeClosed
          split at returned
          · cases (semantics.pure_inv returned).1
          · have returned := semantics.pure_bind_inv _ _ _ _ _ returned
            split at returned
            · cases (semantics.pure_inv returned).1
            · have returned := semantics.pure_bind_inv _ _ _ _ _ returned
              split at returned
              · split at returned
                · split at returned
                  · obtain ⟨value, state⟩ := semantics.pure_inv returned
                    cases value
                    cases state
                    exact ⟨childAfter, custodyAfter, pumpsAfter, runtimeAfter,
                      ⟨root, receipt⟩, childExecution, custodyExecution, pumpsExecution,
                      ⟨runtime, runtimeExecution, runtimeClosed⟩, targetExecution, rfl⟩
                  · cases (semantics.pure_inv returned).1
                · cases (semantics.pure_inv returned).1
              · cases (semantics.pure_inv returned).1

theorem settled_custody_provenance (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (before after : world) (result : LaunchCustodyReceipt)
    (execution : owner.SettlesCustody io before (.ok result) after) :
    owner.ReadsLocalCustody io before after ∨
    (∃ (registration : Guard.Registration.Registration) (readAt terminatedAt : world)
      (receipt : Guard.Registration.ReleaseEffects.Released registration.token),
      owner.ReadsGuardedCustody io registration before readAt ∧
      owner.TerminatesRegistration io registration readAt (.ok ()) terminatedAt ∧
      io.execute registration.releaseReceipt terminatedAt (.ok receipt) after) ∨
    (∃ (registration : Guard.Registration.TentativeRegistration) (readAt abortedAt : world)
      (receipt : Guard.Client.Client.Acknowledged (.abort registration.token)),
      owner.ReadsTentativeCustody io registration before readAt ∧
      io.execute registration.abort readAt (.ok ()) abortedAt ∧
      io.execute registration.abortReceipt abortedAt (.ok receipt) after) := by
  obtain ⟨readAt, custody, read, continued⟩ := io.bind_inv execution
  cases custody with
  | «local» =>
    obtain ⟨_, same⟩ := io.pure_inv continued
    exact .inl (same ▸ read)
  | registering registrar group => cases (io.pure_inv continued).1
  | guarded registration =>
    obtain ⟨terminatedAt, terminated, stopped, continued⟩ := io.bind_inv continued
    cases terminated with
    | error error => cases (io.pure_inv continued).1
    | ok terminated =>
      cases terminated
      obtain ⟨releasedAt, released, release, returned⟩ := io.bind_inv continued
      cases released with
      | error error => cases (io.pure_inv returned).1
      | ok released =>
        obtain ⟨_, same⟩ := io.pure_inv returned
        exact .inr (.inl ⟨registration, readAt, terminatedAt, released, read, stopped, same ▸ release⟩)
  | tentative registration =>
    obtain ⟨abortedAt, aborted, abort, continued⟩ := io.bind_inv continued
    cases aborted with
    | error error => cases (io.pure_inv continued).1
    | ok aborted =>
      cases aborted
      obtain ⟨receiptAt, receipt, readReceipt, returned⟩ := io.bind_inv continued
      cases receipt with
      | error error => cases (io.pure_inv returned).1
      | ok receipt =>
        obtain ⟨_, same⟩ := io.pure_inv returned
        exact .inr (.inr ⟨registration, readAt, abortedAt, receipt, read, abort, same ▸ readReceipt⟩)

/-- Success is either the unchanged cached result or a newly executed settlement. -/
theorem close_body_cached_or_fresh (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary (Option LaunchCompletion) world semantics)
    (owner : LaunchCleanupOwner) (before after : world × Option LaunchCompletion)
    (completion : LaunchCompletion)
    (execution : owner.ExecutesCloseBody memory.atomic before (.ok completion) after) :
    (before.2 = some completion ∧ after = before) ∨
      ∃ settleBefore settleAfter,
        before.2 = none ∧ owner.SettlesResources semantics settleBefore (.ok completion) settleAfter ∧
          after = (settleAfter, some completion) := by
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases cached with
  | some cached =>
    obtain ⟨sameResult, state⟩ := memory.atomic.pure_inv continued
    cases sameResult
    exact .inl ⟨same.symm, state⟩
  | none =>
    have continued := memory.atomic.pure_bind_inv _ _ _ _ _ continued
    obtain ⟨startedAt, started, _, continued⟩ := memory.atomic.bind_inv continued
    cases started
    obtain ⟨readTaskAt, task, _, continued⟩ := memory.atomic.bind_inv continued
    cases task with
    | none => cases (memory.atomic.pure_inv continued).1
    | some task =>
      obtain ⟨joinedAt, joined, _, continued⟩ := memory.atomic.bind_inv continued
      cases joined with
      | error error => cases (memory.atomic.pure_inv continued).1
      | ok joined =>
        cases joined
        obtain ⟨settledAt, result, settled, continued⟩ := memory.atomic.bind_inv continued
        obtain ⟨_, settlement⟩ := memory.lift_inv settled
        cases result with
        | error error => cases (memory.atomic.pure_inv continued).1
        | ok result =>
          obtain ⟨publishedAt, published, stored, returned⟩ := memory.atomic.bind_inv continued
          cases published
          have stored := memory.set_inv stored
          obtain ⟨sameResult, state⟩ := memory.atomic.pure_inv returned
          cases sameResult
          exact .inr ⟨joinedAt.1, settledAt.1, same.symm, settlement, state.trans stored⟩

theorem close_checked_has_locked_execution (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary (Option LaunchCompletion) world semantics)
    (owner : LaunchCleanupOwner) (before after : world) (completion : LaunchCompletion)
    (execution : semantics.execute (owner.closeChecked) before (.ok completion) after) :
    ∃ first last initial final,
      owner.CompletionCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      owner.ExecutesCloseBody memory.atomic (first, initial) (.ok completion) (last, final) := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv execution
  exact ⟨first, last, initial, final, ⟨entered, left, initialCell, finalCell⟩, ran⟩

theorem close_body_cache_origin (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option LaunchCompletion) world io)
    (owner : LaunchCleanupOwner) (before after : world × Option LaunchCompletion)
    (result : Except Error LaunchCompletion) (completion : LaunchCompletion)
    (execution : owner.ExecutesCloseBody memory.atomic before result after)
    (cached : after.2 = some completion) :
    (before.2 = some completion ∧ after = before) ∨
      ∃ settleBefore,
        owner.SettlesResources io settleBefore (.ok completion) after.1 := by
  obtain ⟨readAt, stored, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases stored with
  | some stored =>
    obtain ⟨_, unchanged⟩ := memory.atomic.pure_inv continued
    exact .inl ⟨by simpa only [unchanged] using cached, unchanged⟩
  | none =>
    have continued := memory.atomic.pure_bind_inv _ _ _ _ _ continued
    obtain ⟨startedAt, started, startedExecution, continued⟩ := memory.atomic.bind_inv continued
    cases started
    have startedCell := (memory.lift_inv startedExecution).1
    obtain ⟨readTaskAt, task, readTask, continued⟩ := memory.atomic.bind_inv continued
    have taskCell := (memory.lift_inv readTask).1
    cases task with
    | none =>
      have unchanged := (memory.atomic.pure_inv continued).2
      simp only [unchanged, taskCell, startedCell, ← same] at cached
      cases cached
    | some task =>
      obtain ⟨joinedAt, joined, joinedExecution, continued⟩ := memory.atomic.bind_inv continued
      have joinedCell := (memory.lift_inv joinedExecution).1
      cases joined with
      | error error =>
        have unchanged := (memory.atomic.pure_inv continued).2
        simp only [unchanged, joinedCell, taskCell, startedCell, ← same] at cached
        cases cached
      | ok joined =>
        cases joined
        obtain ⟨settledAt, settled, settledExecution, continued⟩ := memory.atomic.bind_inv continued
        obtain ⟨settledCell, settlement⟩ := memory.lift_inv settledExecution
        cases settled with
        | error error =>
          have unchanged := (memory.atomic.pure_inv continued).2
          simp only [unchanged, settledCell, joinedCell, taskCell, startedCell, ← same] at cached
          cases cached
        | ok settled =>
          obtain ⟨publishedAt, published, publishedExecution, returned⟩ := memory.atomic.bind_inv continued
          cases published
          have stored := memory.set_inv publishedExecution
          have unchanged := (memory.atomic.pure_inv returned).2
          have sameCompletion : settled = completion := by
            simpa only [unchanged, stored, Option.some.injEq] using cached
          cases sameCompletion
          exact .inr ⟨joinedAt.1, by simpa only [unchanged, stored, LaunchCleanupOwner.SettlesResources] using settlement⟩

def CompletionCacheInvariant (post : world → LaunchCompletion → Prop)
    (state : world) (cache : Option LaunchCompletion) : Prop :=
  ∀ completion, cache = some completion → post state completion

theorem close_body_preserves_cache (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option LaunchCompletion) world io) (owner : LaunchCleanupOwner)
    (post : world → LaunchCompletion → Prop)
    (settlement : ∀ before after completion, owner.SettlesResources io before (.ok completion) after → post after completion)
    (before after : world × Option LaunchCompletion) (result : Except Error LaunchCompletion)
    (initial : CompletionCacheInvariant post before.1 before.2)
    (execution : owner.ExecutesCloseBody memory.atomic before result after) :
    CompletionCacheInvariant post after.1 after.2 := by
  intro completion cached
  rcases close_body_cache_origin io memory owner before after result completion execution cached with
    unchanged | fresh
  · exact unchanged.2 ▸ initial completion unchanged.1
  · obtain ⟨settleBefore, settled⟩ := fresh
    exact settlement settleBefore after.1 completion settled

theorem close_history_preserves_cache (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option LaunchCompletion) world io) (owner : LaunchCleanupOwner)
    (post : world → LaunchCompletion → Prop)
    (settlement : ∀ before after completion, owner.SettlesResources io before (.ok completion) after → post after completion)
    (frame : Option LaunchCompletion → world → world → Prop)
    (framePreserves : ∀ cache before after, CompletionCacheInvariant post before cache → frame cache before after →
      CompletionCacheInvariant post after cache)
    (initial : world) (after : world × Option LaunchCompletion)
    (history : owner.CloseControl (fun action => Memory.History memory.atomic action frame (initial, none) after)) :
    CompletionCacheInvariant post after.1 after.2 := by
  exact Memory.History.preserves memory.atomic _ frame (CompletionCacheInvariant post)
    (fun before after result initial execution =>
      close_body_preserves_cache io memory owner post settlement before after result initial execution)
    framePreserves (by intro completion impossible; cases impossible) history

/-- A managed finalizer cannot manufacture success from a retained error or an error handler. -/
theorem managed_finish_provenance (semantics : MonadSemantics IO world)
    (catching : CatchBoundary IO semantics)
    (handle : Handle) (root : RootEffects.Observation) (retained : Option Error)
    (before after : world) (completion : Completion)
    (execution : handle.Finishes semantics root retained before completion after) :
    retained = none ∧ ∃ bodyAfter runtimeAfter childAfter stdout stderr child,
      handle.SettlesCustodyAndPumps semantics before stdout stderr bodyAfter ∧
      handle.ReleasesRuntime semantics bodyAfter (.ok ()) runtimeAfter ∧
      handle.ReleasesChild semantics runtimeAfter (.ok child) childAfter ∧
      child.1 = root.pid ∧ root.pid = completion.processGroup.value ∧
      stdout.rootPid = root.pid ∧ stderr.rootPid = root.pid ∧
      stdout.log = completion.stdoutLog ∧ stderr.log = completion.stderrLog ∧
      root.exitCode = completion.result.exitCode ∧
      stdout.count = completion.result.stdoutBytes ∧ stderr.count = completion.result.stderrBytes ∧
      handle.DrainsSupervisor semantics childAfter after := by
  unfold Handle.Finishes at execution
  obtain ⟨bodyAfter, body, bodyExecution, continued⟩ := semantics.bind_inv execution
  obtain ⟨runtimeAfter, runtime, runtimeExecution, continued⟩ := semantics.bind_inv continued
  obtain ⟨childAfter, child, childExecution, returned⟩ := semantics.bind_inv continued
  cases child with
  | error error =>
    dsimp only at returned
    split at returned
    · obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
      cases (semantics.pure_inv returned).1
    · cases (semantics.pure_inv returned).1
  | ok child =>
    dsimp only at returned
    split at returned
    · obtain ⟨_, _, _, draining⟩ := semantics.bind_inv returned
      obtain ⟨_, _, _, returned⟩ := semantics.bind_inv draining
      split at returned <;> cases (semantics.pure_inv returned).1
    · cases body with
      | error error =>
        split at returned <;> try contradiction
        · cases (semantics.pure_inv returned).1
      | ok body =>
        rcases body with ⟨released, stdout, stderr⟩
        split at returned <;> try contradiction
        · obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
          cases (semantics.pure_inv returned).1
        · rename_i bodySame runtimeClosed
          cases (Except.ok.inj bodySame)
          split at returned
          · rename_i pumpMatches
            split at returned
            · rename_i rootMatches
              split at returned
              · rename_i childMatches
                obtain ⟨advanceAfter, advanced, advancedExecution, returned⟩ := semantics.bind_inv returned
                cases advanced with
                | error error =>
                  obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
                  cases (semantics.pure_inv returned).1
                | ok advanced =>
                  cases advanced
                  obtain ⟨same, state⟩ := semantics.pure_inv returned
                  cases same
                  cases state
                  cases retained with
                  | some error => cases (semantics.pure_inv bodyExecution).1
                  | none =>
                    have bodyExecution := catch_error_success semantics catching _ _ _ _ _ bodyExecution
                    exact ⟨rfl, bodyAfter, runtimeAfter, childAfter, stdout, stderr, child,
                      ⟨released, bodyExecution⟩, ⟨runtime, runtimeExecution, runtimeClosed⟩,
                      childExecution, childMatches, rootMatches, pumpMatches.1, pumpMatches.2.1,
                      pumpMatches.2.2.1, pumpMatches.2.2.2, rfl, rfl, rfl, advancedExecution⟩
              · obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
                cases (semantics.pure_inv returned).1
            · obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
              cases (semantics.pure_inv returned).1
          · obtain ⟨_, _, _, returned⟩ := semantics.bind_inv returned
            cases (semantics.pure_inv returned).1

theorem managed_pumps_provenance (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (handle : Handle)
    (before after : world) (stdout : PumpEffects.Delivered .stdout)
    (stderr : PumpEffects.Delivered .stderr)
    (execution : handle.SettlesCustodyAndPumps semantics before stdout stderr after) :
    ∃ receiptBefore receiptAfter joinsBefore between,
      handle.ReadsReleaseReceipt semantics receiptBefore receiptAfter ∧
      handle.PumpWorkers (fun stdoutWorker stderrWorker =>
        semantics.execute (PumpEffects.waitWorker stdoutWorker) joinsBefore (.ok stdout) between ∧
        semantics.execute (PumpEffects.waitWorker stderrWorker) between (.ok stderr) after) := by
  obtain ⟨released, execution⟩ := execution
  obtain ⟨observedAt, observed, _, continued⟩ := semantics.bind_inv execution
  cases observed with
  | error error => cases (semantics.pure_inv continued).1
  | ok observed =>
    cases observed
    obtain ⟨absentAt, absent, _, continued⟩ := semantics.bind_inv continued
    cases absent with
    | error error => cases (semantics.pure_inv continued).1
    | ok absent =>
      cases absent
      obtain ⟨closedAt, closed, _, continued⟩ := semantics.bind_inv continued
      cases closed with
      | error error => cases (semantics.pure_inv continued).1
      | ok closed =>
        cases closed
        obtain ⟨receiptAt, receipt, read, continued⟩ := semantics.bind_inv continued
        cases receipt with
        | error error => cases (semantics.pure_inv continued).1
        | ok receipt =>
          obtain ⟨pumpedAt, pumped, pumpedExecution, returned⟩ := semantics.bind_inv continued
          cases pumped with
          | error error => cases (semantics.pure_inv returned).1
          | ok pumped =>
            obtain ⟨value, state⟩ := semantics.pure_inv returned
            cases state
            cases value
            obtain ⟨joinsBefore, between, joinedOut, joinedErr⟩ :=
              await_workers_io_provenance semantics runtime _ _ _ receiptAt after _ _ pumpedExecution
            exact ⟨closedAt, receiptAt, joinsBefore, between, ⟨_, read⟩, joinedOut, joinedErr⟩

theorem managed_custody_pumps_source (io : MonadSemantics IO world) (handle : Handle)
    (before after : world) (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : handle.SettlesCustodyAndPumps io before stdout stderr after) :
    ∃ receiptBefore receiptAfter timeout,
      handle.ReadsReleaseReceipt io receiptBefore receiptAfter ∧
      handle.PumpWorkers (fun stdoutWorker stderrWorker =>
        io.execute (PumpEffects.awaitWorkers stdoutWorker stderrWorker timeout)
          receiptAfter (.ok (stdout, stderr)) after) := by
  obtain ⟨released, execution⟩ := execution
  obtain ⟨observedAt, observed, _, continued⟩ := io.bind_inv execution
  cases observed with
  | error error => cases (io.pure_inv continued).1
  | ok observed =>
    cases observed
    obtain ⟨absentAt, absent, _, continued⟩ := io.bind_inv continued
    cases absent with
    | error error => cases (io.pure_inv continued).1
    | ok absent =>
      cases absent
      obtain ⟨closedAt, closed, _, continued⟩ := io.bind_inv continued
      cases closed with
      | error error => cases (io.pure_inv continued).1
      | ok closed =>
        cases closed
        obtain ⟨receiptAt, receipt, read, continued⟩ := io.bind_inv continued
        cases receipt with
        | error error => cases (io.pure_inv continued).1
        | ok receipt =>
          obtain ⟨pumpedAt, pumped, pumpedExecution, returned⟩ := io.bind_inv continued
          cases pumped with
          | error error => cases (io.pure_inv returned).1
          | ok pumped =>
            obtain ⟨value, state⟩ := io.pure_inv returned
            cases state
            cases value
            exact ⟨closedAt, receiptAt, _, ⟨_, read⟩, pumpedExecution⟩

theorem finish_publish_success (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (root : RootEffects.Observation) (retained : Option Error)
    (before after : world × OperationState) (completion : Completion)
    (execution : handle.FinishesAndPublishes memory.atomic root retained before (.ok completion) after) :
    handle.Finishes semantics root retained before.1 completion after.1 ∧
      after.2 = .terminal (.ok completion) := by
  obtain ⟨finishedAt, result, finished, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨_, actualFinish⟩ := memory.lift_inv finished
  cases result with
  | retry error retained =>
    obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
    cases (memory.atomic.pure_inv returned).1
  | terminal result =>
    obtain ⟨storedAt, storedUnit, stored, returned⟩ := memory.atomic.bind_inv continued
    cases storedUnit
    have storedState := memory.set_inv stored
    obtain ⟨same, state⟩ := memory.atomic.pure_inv returned
    cases same
    rw [state, storedState]
    exact ⟨actualFinish, rfl⟩

/-- Extract the actual execution of the finish action and its exact entry state. -/
theorem await_body_finish_source (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (root : RootEffects.Observation) (before after : world × OperationState) (completion : Completion)
    (execution : handle.ExecutesAwaitBody memory.atomic root before (.ok completion) after) :
    ∃ retained finishBefore,
      handle.FinishesAndPublishes memory.atomic root retained
        (finishBefore, .exited root retained) (.ok completion) after ∧
      (before.2 = .exited root retained ∨
        (before.2 = .live ∧ retained = none ∧
          handle.ReadsCachedRoot semantics before.1 root finishBefore)) := by
  obtain ⟨readStateAt, state, readState, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv readState
  cases unchanged
  cases state with
  | terminal result =>
    cases result <;> cases (memory.atomic.pure_inv continued).1
  | exited actual retained =>
    dsimp only at continued
    split at continued
    · rename_i matched
      subst actual
      refine ⟨retained, before.1, ?_, .inl same.symm⟩
      rw [same]
      exact continued
    · cases (memory.atomic.pure_inv continued).1
  | live =>
    obtain ⟨cachedAt, cached, cacheExecution, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨_, cachedRoot⟩ := memory.lift_inv cacheExecution
    cases cached with
    | error error =>
      obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
      cases (memory.atomic.pure_inv returned).1
    | ok actual =>
      dsimp only at continued
      split at continued
      · rename_i matched
        subst actual
        obtain ⟨publishedAt, published, stored, continued⟩ := memory.atomic.bind_inv continued
        cases published
        have stored := memory.set_inv stored
        rw [stored] at continued
        exact ⟨none, cachedAt.1, continued, .inr ⟨same.symm, rfl, cachedRoot⟩⟩
      · cases (memory.atomic.pure_inv continued).1

/-- The locked settlement rechecks the exact root observed before acquiring the lock. -/
theorem await_body_root_provenance (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (root : RootEffects.Observation) (before after : world × OperationState) (completion : Completion)
    (execution : handle.ExecutesAwaitBody memory.atomic root before (.ok completion) after) :
    ∃ retained finishBefore,
      handle.Finishes semantics root retained finishBefore completion after.1 ∧
      after.2 = .terminal (.ok completion) ∧
      (before.2 = .exited root retained ∨
        (before.2 = .live ∧ retained = none ∧
          handle.ReadsCachedRoot semantics before.1 root finishBefore)) := by
  obtain ⟨retained, entered, ran, source⟩ := await_body_finish_source semantics memory handle root
    before after completion execution
  obtain ⟨finished, published⟩ := finish_publish_success semantics memory handle root retained
    (entered, .exited root retained) after completion ran
  exact ⟨retained, entered, finished, published, source⟩

theorem await_checked_has_locked_execution (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (before after : world) (completion : Completion)
    (execution : semantics.execute handle.awaitChecked before (.ok completion) after) :
    ∃ first last initial final root,
      handle.OperationCell (fun mutex =>
        (∃ observedAt, handle.WaitsRoot semantics before root observedAt ∧
          memory.enter mutex observedAt first) ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      handle.ExecutesAwaitBody memory.atomic root (first, initial) (.ok completion) (last, final) := by
  obtain ⟨observedAt, observed, waited, continued⟩ := semantics.bind_inv execution
  cases observed with
  | error error =>
    obtain ⟨_, _, _, returned⟩ := semantics.bind_inv continued
    cases (semantics.pure_inv returned).1
  | ok root =>
    obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv continued
    exact ⟨first, last, initial, final, root, ⟨⟨observedAt, waited, entered⟩,
      left, initialCell, finalCell⟩, ran⟩

/-- The pre-lock wait and locked settlement use the same observation. -/
theorem await_checked_root_provenance (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (before after : world) (completion : Completion)
    (execution : semantics.execute handle.awaitChecked before (.ok completion) after) :
    ∃ first last initial root retained finishBefore,
      handle.OperationCell (fun mutex =>
        (∃ observedAt, handle.WaitsRoot semantics before root observedAt ∧
          memory.enter mutex observedAt first) ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last (.terminal (.ok completion))) ∧
      handle.Finishes semantics root retained finishBefore completion last ∧
      (initial = .exited root retained ∨
        (initial = .live ∧ retained = none ∧
          handle.ReadsCachedRoot semantics first root finishBefore)) := by
  obtain ⟨first, last, initial, final, root, locked, ran⟩ :=
    await_checked_has_locked_execution semantics memory handle before after completion execution
  obtain ⟨retained, finishBefore, finished, terminal, origin⟩ :=
    await_body_root_provenance semantics memory handle root (first, initial) (last, final) completion ran
  dsimp only at terminal
  exact ⟨first, last, initial, root, retained, finishBefore, terminal ▸ locked, finished, origin⟩

theorem try_await_body_root_provenance (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (before after : world × OperationState) (completion : Completion)
    (execution : handle.ExecutesTryAwaitBody memory.atomic before (.ok (some completion)) after) :
    ∃ root retained finishBefore,
      handle.Finishes semantics root retained finishBefore completion after.1 ∧
      after.2 = .terminal (.ok completion) ∧
      (before.2 = .exited root retained ∨
        (before.2 = .live ∧ retained = none ∧
          handle.PollsRoot semantics before.1 root finishBefore)) := by
  obtain ⟨readStateAt, state, readState, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv readState
  cases unchanged
  cases state with
  | terminal result =>
    cases result <;> cases (memory.atomic.pure_inv continued).1
  | exited root retained =>
    obtain ⟨finishedAt, result, finished, returned⟩ := memory.atomic.bind_inv continued
    cases result with
    | error error => cases (memory.atomic.pure_inv returned).1
    | ok result =>
      obtain ⟨sameResult, unchanged⟩ := memory.atomic.pure_inv returned
      cases sameResult
      cases unchanged
      obtain ⟨finished, published⟩ := finish_publish_success semantics memory handle root retained
        before after completion finished
      exact ⟨root, retained, before.1, finished, published, .inl same.symm⟩
  | live =>
    obtain ⟨polledAt, polled, pollExecution, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨_, pollChild⟩ := memory.lift_inv pollExecution
    cases polled with
    | error error =>
      obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
      cases (memory.atomic.pure_inv returned).1
    | ok observed =>
      cases observed with
      | none => cases (memory.atomic.pure_inv continued).1
      | some root =>
        obtain ⟨publishedAt, published, stored, continued⟩ := memory.atomic.bind_inv continued
        cases published
        have stored := memory.set_inv stored
        obtain ⟨finishedAt, result, finished, returned⟩ := memory.atomic.bind_inv continued
        cases result with
        | error error => cases (memory.atomic.pure_inv returned).1
        | ok result =>
          obtain ⟨sameResult, unchanged⟩ := memory.atomic.pure_inv returned
          cases sameResult
          cases unchanged
          obtain ⟨finished, terminal⟩ := finish_publish_success semantics memory handle root none
            publishedAt after completion finished
          refine ⟨root, none, publishedAt.1, finished, terminal, .inr
            ⟨same.symm, rfl, ?_⟩⟩
          simpa only [stored, Handle.PollsRoot] using pollChild

theorem try_await_checked_has_locked_execution (semantics : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world semantics)
    (handle : Handle) (before after : world) (completion : Completion)
    (execution : semantics.execute handle.tryAwaitChecked before (.ok (some completion)) after) :
    ∃ first last initial final,
      handle.OperationCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      handle.ExecutesTryAwaitBody memory.atomic (first, initial) (.ok (some completion)) (last, final) := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv execution
  exact ⟨first, last, initial, final, ⟨entered, left, initialCell, finalCell⟩, ran⟩

theorem terminate_body_finish_provenance (io : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world io)
    (handle : Handle) (before after : world × OperationState) (completion : Completion)
    (execution : handle.ExecutesTerminateBody memory.atomic before (.ok completion) after) :
    ∃ root retained finishBefore,
      handle.Finishes io root retained finishBefore completion after.1 ∧ after.2 = .terminal (.ok completion) := by
  obtain ⟨readAt, state, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨_, unchanged⟩ := memory.get_inv read
  cases unchanged
  cases state with
  | terminal result => cases result <;> cases (memory.atomic.pure_inv continued).1
  | exited root retained =>
    exact ⟨root, retained, before.1, finish_publish_success io memory handle root retained before after completion continued⟩
  | live =>
    obtain ⟨createdAt, rootRef, _, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨stoppedAt, stopped, _, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨observedAt, observed, _, continued⟩ := memory.atomic.bind_inv continued
    cases stopped with
    | error error =>
      cases observed with
      | none =>
        dsimp only [fromRegistrar, Except.mapError, Handle.retainTerminationFailure] at continued
        split at continued
        · cases (memory.atomic.pure_inv continued).1
        · obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
          cases (memory.atomic.pure_inv returned).1
      | some observed =>
        cases observed with
        | error _ =>
          obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
          cases (memory.atomic.pure_inv returned).1
        | ok root =>
          dsimp only [fromRegistrar, Except.mapError, Handle.retainTerminationFailure] at continued
          split at continued
          · obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
            cases (memory.atomic.pure_inv returned).1
          · obtain ⟨publishedAt, published, _, continued⟩ := memory.atomic.bind_inv continued
            cases published
            exact ⟨root, some (.registrar error), publishedAt.1,
              finish_publish_success io memory handle root (some (.registrar error)) publishedAt after completion continued⟩
    | ok stopped =>
      cases stopped
      obtain ⟨selectedAt, selected, _, continued⟩ := memory.atomic.bind_inv continued
      cases selected with
      | error error =>
        obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
        cases (memory.atomic.pure_inv returned).1
      | ok root =>
        obtain ⟨publishedAt, published, _, continued⟩ := memory.atomic.bind_inv continued
        cases published
        exact ⟨root, none, publishedAt.1,
          finish_publish_success io memory handle root none publishedAt after completion continued⟩

theorem terminate_checked_has_locked_execution (io : MonadSemantics IO world)
    (memory : Memory.Boundary OperationState world io)
    (handle : Handle) (before after : world) (completion : Completion)
    (execution : io.execute handle.terminateChecked before (.ok completion) after) :
    ∃ first last initial final,
      handle.OperationCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      handle.ExecutesTerminateBody memory.atomic (first, initial) (.ok completion) (last, final) := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv execution
  exact ⟨first, last, initial, final, ⟨entered, left, initialCell, finalCell⟩, ran⟩

theorem retained_pumps_provenance (semantics : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary semantics) (owner : LaunchCleanupOwner)
    (before after : world) (stdout : PumpEffects.Delivered .stdout)
    (stderr : PumpEffects.Delivered .stderr)
    (execution : owner.SettlesPumps semantics before (.ok (stdout, stderr)) after) :
    ∃ stdoutAt stderrAt stdoutWorker stderrWorker joinsBefore between,
      owner.ReadsStdoutWorker semantics before stdoutWorker stdoutAt ∧
      owner.ReadsStderrWorker semantics stdoutAt stderrWorker stderrAt ∧
      semantics.execute (PumpEffects.waitWorker stdoutWorker) joinsBefore (.ok stdout) between ∧
      semantics.execute (PumpEffects.waitWorker stderrWorker) between (.ok stderr) after := by
  obtain ⟨stdoutAt, stdoutTask, readOut, continued⟩ := semantics.bind_inv execution
  obtain ⟨stderrAt, stderrTask, readErr, continued⟩ := semantics.bind_inv continued
  cases stdoutTask with
  | none =>
    cases stderrTask <;> cases (semantics.pure_inv continued).1
  | some stdoutWorker =>
    cases stderrTask with
    | none => cases (semantics.pure_inv continued).1
    | some stderrWorker =>
      obtain ⟨joinsBefore, between, joinedOut, joinedErr⟩ :=
        await_workers_io_provenance semantics runtime stdoutWorker stderrWorker _
          stderrAt after stdout stderr continued
      exact ⟨stdoutAt, stderrAt, stdoutWorker, stderrWorker, joinsBefore, between,
        readOut, readErr, joinedOut, joinedErr⟩

theorem retained_pumps_source (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (before after : world) (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : owner.SettlesPumps io before (.ok (stdout, stderr)) after) :
    ∃ stdoutAt stderrAt stdoutWorker stderrWorker timeout,
      owner.ReadsStdoutWorker io before stdoutWorker stdoutAt ∧
      owner.ReadsStderrWorker io stdoutAt stderrWorker stderrAt ∧
      io.execute (PumpEffects.awaitWorkers stdoutWorker stderrWorker timeout)
        stderrAt (.ok (stdout, stderr)) after := by
  obtain ⟨stdoutAt, stdoutTask, readOut, continued⟩ := io.bind_inv execution
  obtain ⟨stderrAt, stderrTask, readErr, continued⟩ := io.bind_inv continued
  cases stdoutTask with
  | none => cases stderrTask <;> cases (io.pure_inv continued).1
  | some stdoutWorker =>
    cases stderrTask with
    | none => cases (io.pure_inv continued).1
    | some stderrWorker => exact ⟨stdoutAt, stderrAt, stdoutWorker, stderrWorker, _, readOut, readErr, continued⟩

open Process.Settlement

theorem await_invoke_frame (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (lifted : BaseLiftBoundary base io)
    (tasks : TaskFrameBoundary base) (polling : PollingFrameBoundary base)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    {α : Type} (operation : PumpEffects.AwaitEffects.Operation α) (before after : ResourceState) (result : α)
    (execution : io.execute (PumpEffects.AwaitEffects.invoke stdout stderr operation) before result after) :
    ResourceAdvance [] before after := by
  cases operation with
  | finished stream => cases stream <;> exact polling.finished (lifted.lift_inv execution)
  | join stream => cases stream <;> exact waitWorker_frame base io lifted tasks _ before after result execution
  | clock => exact polling.clock (lifted.lift_inv execution)
  | sleep => exact polling.sleep (lifted.lift_inv execution)

theorem await_workers_frame (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskFrameBoundary base) (polling : PollingFrameBoundary base)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat)
    (before after : ResourceState) (result : PumpEffects.AwaitEffects.Result)
    (execution : io.execute (PumpEffects.awaitWorkers stdout stderr timeout) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨timedAt, started, clocked, awaited⟩ := io.bind_inv execution
  have clockFrame := polling.clock (lifted.lift_inv clocked)
  obtain ⟨projectAt, checked, ran, returned⟩ := io.bind_inv awaited
  obtain ⟨_, same⟩ := io.pure_inv returned
  cases same
  obtain ⟨_, _, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => ResourceAdvance [] before after)
    (PumpEffects.AwaitEffects.machine (started + timeout * 1_000_000) timeout)
    (PumpEffects.AwaitEffects.invoke stdout stderr)
    (fun {α} {operation} {before} {after} {result} execution =>
      await_invoke_frame base io lifted tasks polling stdout stderr operation before after result execution)
    () timedAt after checked ran
  exact clockFrame.trans [] _ _ _ (resource_observations_frame observed)

theorem supervisor_drain_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Model.Managed.State ResourceState io) (frames : CellFrames io memory)
    (handle : Handle) (before after : ResourceState)
    (execution : handle.DrainsSupervisor io before after) : ResourceAdvance [] before after := by
  obtain ⟨readAt, current, read, continued⟩ := io.bind_inv execution
  have frame := cell_get_frame io memory frames _ before readAt current read
  split at continued
  · obtain ⟨_, unchanged⟩ := io.pure_inv continued
    exact unchanged ▸ frame
  · exact ResourceAdvance.trans [] _ _ _ frame
      (advance_state_frame io memory frames _ _ readAt after (.ok ()) continued)

theorem managed_runtime_release_refines (io : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary io) (handle : Handle) (lease : Nat)
    (control : handle.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      ∃ memory, DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory))
    (before after : ResourceState)
    (execution : handle.ReleasesRuntime io before (.ok ()) after) :
    handle.RuntimeControl (fun _ readyName _ _ => DirectoryRetired lease readyName after) := by
  obtain ⟨memory, invariant⟩ := control
  obtain ⟨receipt, ran, success⟩ := execution
  exact directory_mutex_refines_retirement io _ lease _ memory _ _
    (fun {_} {operation} {before} {after} {result} executed =>
      directory_invoke_refines io runtime _ _ _ memory invariant.catching invariant.native
        operation before after result executed)
    before after receipt (fun first state _ contents => invariant.owned first state contents)
    (fun last left => invariant.unlock last after left) ran success

theorem managed_runtime_release_frame (io : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary io) (handle : Handle) (lease : Nat)
    (control : handle.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      ∃ memory, DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory))
    (before after : ResourceState)
    (execution : handle.ReleasesRuntime io before (.ok ()) after) : ResourceAdvance [] before after := by
  obtain ⟨memory, invariant⟩ := control
  obtain ⟨receipt, ran, success⟩ := execution
  exact directory_mutex_success_frame io runtime _ lease _ _ memory _ invariant before after receipt ran success

theorem retained_runtime_release_refines (io : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary io) (owner : LaunchCleanupOwner) (lease : Nat)
    (control : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      ∃ memory, DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory))
    (before after : ResourceState)
    (execution : owner.ReleasesRuntime io before (.ok ()) after) :
    owner.RuntimeControl (fun _ readyName _ _ => DirectoryRetired lease readyName after) := by
  obtain ⟨memory, invariant⟩ := control
  obtain ⟨receipt, ran, success⟩ := execution
  exact directory_mutex_refines_retirement io _ lease _ memory _ _
    (fun {_} {operation} {before} {after} {result} executed =>
      directory_invoke_refines io runtime _ _ _ memory invariant.catching invariant.native
        operation before after result executed)
    before after receipt (fun first state _ contents => invariant.owned first state contents)
    (fun last left => invariant.unlock last after left) ran success

theorem retained_runtime_release_frame (io : MonadSemantics IO ResourceState)
    (runtime : Machine.LoopBoundary io) (owner : LaunchCleanupOwner) (lease : Nat)
    (control : owner.RuntimeControl (fun directory readyName closeDescriptor mutex =>
      ∃ memory, DirectoryControlInvariant io directory lease readyName closeDescriptor mutex memory))
    (before after : ResourceState)
    (execution : owner.ReleasesRuntime io before (.ok ()) after) : ResourceAdvance [] before after := by
  obtain ⟨memory, invariant⟩ := control
  obtain ⟨receipt, ran, success⟩ := execution
  exact directory_mutex_success_frame io runtime _ lease _ _ memory _ invariant before after receipt ran success

theorem retained_target_inactivation_frame (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner)
    (control : owner.TargetControl (fun cell _ _ =>
      ∃ memory : Memory.Boundary cell ResourceState io, CellFrames io memory))
    (before after : ResourceState) (execution : owner.InactivatesTarget io before after) :
    ResourceAdvance [] before after := by
  obtain ⟨memory, frames⟩ := control
  exact cell_set_frame io memory frames _ _ before after execution

/-- A successful post-exit retirement acquired the stdin mutex and ran
the child release while holding it. A busy writer yields no receipt. -/
private theorem managed_child_release_locked
    (io : MonadSemantics IO ResourceState)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (locking : ChildRetirement.LockBoundary io atomic) (handle : Handle)
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : handle.ReleasesChild io before (.ok result) after) :
    ∃ first last, ResourceAdvance [] before first ∧ ResourceAdvance [] last after ∧
      io.execute (StdinEffects.releaseChecked handle.child handle.childRelease
        handle.closeStdinHandle "close exited child stdin") first (.ok result) last := by
  obtain ⟨middle, outcome, locked, returned⟩ := io.bind_inv execution
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases unchanged
  cases outcome with
  | none => cases same
  | some actual =>
    change Except.ok result = actual at same
    subst actual
    obtain ⟨first, last, _, _, entered, left, _, _, lifted⟩ := locking.input.try_lock_inv locked
    exact ⟨first, last, locking.inputEnter entered, locking.inputLeave left, (locking.input.lift_inv lifted).2⟩

theorem managed_child_release_refines
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO ChildRetirement.State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (locking : ChildRetirement.LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (handle : Handle) (pid : UInt32) (identity lease : Nat)
    (control : handle.ChildReleaseControl (fun children released closeHandle _ =>
      ChildRetirement.ControlInvariant names io childIO atomic locking pid identity lease
        children released closeHandle))
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : handle.ReleasesChild io before (.ok result) after) :
    result.1 = pid ∧ after.retired lease = true := by
  obtain ⟨first, last, _, left, ran⟩ := managed_child_release_locked io atomic locking handle before after result execution
  obtain ⟨same, retired⟩ := ChildRetirement.release_mutex_io_refines names io childIO atomic locking catching _ _ _ control.native
    pid identity lease _ first last result (fun state _ owned => control.owned state owned)
    (fun final done => control.unlock final last done) ran
  exact ⟨same, left.retired lease retired⟩

theorem managed_child_release_frame
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO ChildRetirement.State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (locking : ChildRetirement.LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (handle : Handle) (pid : UInt32) (identity lease : Nat)
    (control : handle.ChildReleaseControl (fun children released closeHandle _ =>
      ChildRetirement.ControlInvariant names io childIO atomic locking pid identity lease
        children released closeHandle))
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : handle.ReleasesChild io before (.ok result) after) : ResourceAdvance [] before after := by
  obtain ⟨first, last, entered, left, ran⟩ := managed_child_release_locked io atomic locking handle before after result execution
  have frame := ChildRetirement.release_mutex_io_frame names io childIO atomic locking catching _ _ _ pid identity lease
    control _ first last result ran
  exact ResourceAdvance.trans [] before first after entered (ResourceAdvance.trans [] first last after frame left)

theorem retained_child_release_refines
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO ChildRetirement.State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (locking : ChildRetirement.LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildReleaseControl (fun children released closeHandle _ =>
      ChildRetirement.ControlInvariant names io childIO atomic locking pid identity lease
        children released closeHandle))
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : owner.ReleasesChild io before (.ok result) after) :
    result.1 = pid ∧ after.retired lease = true :=
  ChildRetirement.release_mutex_io_refines names io childIO atomic locking catching _ _ _ control.native
    pid identity lease _ before after result (fun first _ owned => control.owned first owned)
    (fun last left => control.unlock last after left) execution

theorem retained_child_release_frame
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO ChildRetirement.State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (locking : ChildRetirement.LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildReleaseControl (fun children released closeHandle _ =>
      ChildRetirement.ControlInvariant names io childIO atomic locking pid identity lease
        children released closeHandle))
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : owner.ReleasesChild io before (.ok result) after) : ResourceAdvance [] before after :=
  ChildRetirement.release_mutex_io_frame names io childIO atomic locking catching _ _ _ pid identity lease
    control _ before after result execution

theorem child_read_refines_ownership
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity lease : Nat)
    (before after : ResourceState) (child : StdinEffects.ChildState)
    (ownedCell : handle.ChildCell (fun mutex => ∀ locked state,
      memory.enter mutex before locked → memory.contents mutex locked state →
        ∀ child, state = some child → ChildRetirement.ActiveValid names pid identity lease locked child))
    (unlock : handle.ChildCell (fun mutex => ∀ locked,
      memory.leave mutex locked after → ResourceAdvance [] locked after))
    (execution : handle.ReadsChild io before child after) :
    ChildRetirement.ActiveValid names pid identity lease after child := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, _, ran⟩ := memory.lock_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv ran
  have worldSame := congrArg Prod.fst unchanged
  dsimp only at worldSame
  subst last
  have valid := ownedCell first initial entered initialCell child same.symm
  exact ChildRetirement.ActiveValid.advance names pid identity lease child first after valid
    (unlock first left)

theorem child_try_read_refines_ownership
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (handle : Handle) (pid : UInt32) (identity lease : Nat)
    (before after : ResourceState) (child : StdinEffects.ChildState)
    (ownedCell : handle.ChildCell (fun mutex => ∀ locked state,
      memory.enter mutex before locked → memory.contents mutex locked state →
        ∀ child, state = some child → ChildRetirement.ActiveValid names pid identity lease locked child))
    (unlock : handle.ChildCell (fun mutex => ∀ locked,
      memory.leave mutex locked after → ResourceAdvance [] locked after))
    (execution : handle.TryReadsChild io before child after) :
    ChildRetirement.ActiveValid names pid identity lease after child := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, _, ran⟩ := memory.try_lock_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv ran
  have worldSame := congrArg Prod.fst unchanged
  dsimp only at worldSame
  subst last
  have valid := ownedCell first initial entered initialCell child same.symm
  exact ChildRetirement.ActiveValid.advance names pid identity lease child first after valid
    (unlock first left)

theorem retained_child_read_refines_ownership
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io memory pid identity lease))
    (before after : ResourceState) (child : StdinEffects.ChildState)
    (execution : owner.ReadsChild io before child after) :
    ChildRetirement.ActiveValid names pid identity lease after child := by
  obtain ⟨first, last, initial, final, _, left, initialCell, _, ran⟩ := memory.lock_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv ran
  have worldSame := congrArg Prod.fst unchanged
  dsimp only at worldSame
  subst last
  have valid := control.owned first initial initialCell child same.symm
  exact ChildRetirement.ActiveValid.advance names pid identity lease child first after valid
    (control.unlock first after left)

theorem retained_child_try_read_refines_ownership (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io memory pid identity lease))
    (before after : ResourceState) (child : StdinEffects.ChildState)
    (execution : owner.TryReadsChild io before child after) :
    ChildRetirement.ActiveValid names pid identity lease after child := by
  obtain ⟨first, last, initial, final, _, left, initialCell, _, ran⟩ := memory.try_lock_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv ran
  have worldSame := congrArg Prod.fst unchanged
  dsimp only at worldSame
  subst last
  have valid := control.owned first initial initialCell child same.symm
  exact ChildRetirement.ActiveValid.advance names pid identity lease child first after valid
    (control.unlock first after left)

private theorem sample_child_exit_provenance (io : MonadSemantics IO world)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (before after : world) (observation : RootEffects.Observation)
    (execution : io.execute (sampleChildExit children) before (.ok observation) after) :
    ∃ readAt child, io.execute (children.atomically get) before (some child) readAt ∧
      RootEffects.ChildWait io child readAt observation after := by
  obtain ⟨readAt, child, read, continued⟩ := io.bind_inv execution
  cases child with
  | none => cases (io.pure_inv continued).1
  | some child =>
    obtain ⟨waitedAt, waited, waitedExecution, returned⟩ := io.bind_inv continued
    cases waited with
    | error error => cases (io.pure_inv returned).1
    | ok actual =>
      obtain ⟨same, state⟩ := io.pure_inv returned
      cases same
      cases state
      exact ⟨readAt, child, read, waitedExecution⟩

theorem retained_root_sample_provenance (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) (observation : RootEffects.Observation)
    (execution : owner.SamplesRoot io before (.ok observation) after) :
    ∃ readAt child, owner.ReadsChild io before child readAt ∧
      RootEffects.ChildWait io child readAt observation after := by
  exact sample_child_exit_provenance io _ before after observation execution

/-- A wait either replays this exact receipt or reads and waits on the actual child. -/
theorem wait_root_provenance (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option RootEffects.Observation) world io)
    (handle : Handle) (before after : world) (root : RootEffects.Observation)
    (execution : handle.WaitsRoot io before root after) :
    handle.RootCell (fun mutex => ∃ first last,
      memory.enter mutex before first ∧ memory.leave mutex last after ∧
      memory.contents mutex last (some root) ∧
      ((memory.contents mutex first (some root) ∧ last = first) ∨
        (memory.contents mutex first none ∧ ∃ readAt child,
          handle.ReadsChild io first child readAt ∧ RootEffects.ChildWait io child readAt root last))) := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ :=
    memory.lock_inv execution
  obtain ⟨readAt, cached, read, continued⟩ := memory.atomic.bind_inv ran
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  dsimp only at same
  subst initial
  cases cached with
  | some cached =>
    obtain ⟨value, state⟩ := memory.atomic.pure_inv continued
    cases value
    cases state
    exact ⟨first, first, entered, left, finalCell, .inl ⟨initialCell, rfl⟩⟩
  | none =>
    obtain ⟨sampledAt, result, sampled, continued⟩ := memory.atomic.bind_inv continued
    obtain ⟨_, sampled⟩ := memory.lift_inv sampled
    cases result with
    | error error => cases (memory.atomic.pure_inv continued).1
    | ok observed =>
      obtain ⟨storedAt, ignored, stored, returned⟩ := memory.atomic.bind_inv continued
      cases ignored
      obtain ⟨value, state⟩ := memory.atomic.pure_inv returned
      cases value
      rw [memory.set_inv stored] at state
      cases state
      exact ⟨first, _, entered, left, finalCell, .inr ⟨initialCell,
        sample_child_exit_provenance io _ _ _ _ sampled⟩⟩

theorem retained_root_sample_refines
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io memory pid identity lease))
    (before after : ResourceState) (observation : RootEffects.Observation)
    (execution : owner.SamplesRoot io before (.ok observation) after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  obtain ⟨readAt, child, read, waited⟩ := retained_root_sample_provenance io owner before after observation execution
  exact ChildRetirement.child_wait_io_refines_reaping names io native pid identity lease child readAt after observation
    (retained_child_read_refines_ownership names io memory owner pid identity lease control before readAt child read)
    waited

theorem retained_root_producers_refine (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io memory pid identity lease)) :
    owner.RootProducersControl (fun wait poll =>
      (∀ before after observation, io.execute wait before (.ok observation) after →
        observation.pid = pid ∧ after.kernel.rootReaped identity = true) ∧
      (∀ before after observation, io.execute poll before (.ok (some observation)) after →
        observation.pid = pid ∧ after.kernel.rootReaped identity = true)) := by
  constructor
  · intro before after observation execution
    exact retained_root_sample_refines names io native memory owner pid identity lease control before after observation execution
  · intro before after observation execution
    obtain ⟨readAt, child, read, continued⟩ := io.bind_inv execution
    cases child with
    | none => cases (io.pure_inv continued).1
    | some child =>
      cases child with
      | none => cases (io.pure_inv continued).1
      | some child =>
        have owned := retained_child_try_read_refines_ownership names io memory owner pid identity lease control before readAt child read
        exact ChildRetirement.child_poll_io_refines_reaping names io native pid identity lease child readAt after observation owned continued

theorem retained_root_producers_preserve_authority (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (frames : ReapCellFrames io children identity) :
    owner.RootProducersControl (fun wait poll =>
      (∀ before after result, RootCacheInvariant pid identity before none →
        io.execute wait before result after → match result with
          | .error _ => RootCacheInvariant pid identity after none
          | .ok observation => RootCacheInvariant pid identity after (some observation)) ∧
      (∀ before after result, RootCacheInvariant pid identity before none →
        io.execute poll before result after → match result with
          | .error _ | .ok none => RootCacheInvariant pid identity after none
          | .ok (some observation) => RootCacheInvariant pid identity after (some observation))) := by
  constructor
  · intro before after result initial execution
    obtain ⟨readAt, child, read, continued⟩ := io.bind_inv execution
    have readFrame := cell_read_preserves_root io children identity frames _ before readAt child read
    have live := initial.advance pid identity before readAt none readFrame.1 (fun _ => readFrame.2)
    cases child with
    | none =>
      obtain ⟨same, unchanged⟩ := io.pure_inv continued
      cases same
      cases unchanged
      exact live
    | some child =>
      have owned := retained_child_read_refines_ownership names io children owner pid identity lease control before readAt child read
      obtain ⟨waitedAt, waited, waitRan, returned⟩ := io.bind_inv continued
      have valid : match waited with
          | .error _ => RootCacheInvariant pid identity waitedAt none
          | .ok observation => RootCacheInvariant pid identity waitedAt (some observation) := by
        cases child <;> cases waited <;>
          exact wait_sample_refines names io native _ pid identity owned.1 owned.2.1 readAt waitedAt _ live waitRan
      cases waited <;> obtain ⟨same, unchanged⟩ := io.pure_inv returned <;> cases same <;> cases unchanged <;> exact valid
  · intro before after result initial execution
    obtain ⟨readAt, child, read, continued⟩ := io.bind_inv execution
    have readFrame := cell_try_read_preserves_root io children identity frames _ before readAt child read
    have live := initial.advance pid identity before readAt none readFrame.1 (fun _ => readFrame.2)
    cases child with
    | none =>
      obtain ⟨same, unchanged⟩ := io.pure_inv continued
      cases same
      cases unchanged
      exact live
    | some child =>
      cases child with
      | none =>
        obtain ⟨same, unchanged⟩ := io.pure_inv continued
        cases same
        cases unchanged
        exact live
      | some child =>
        have owned := retained_child_try_read_refines_ownership names io children owner pid identity lease control before readAt child read
        cases child
        all_goals
          have refined := poll_sample_refines names io native _ pid identity owned.1 owned.2.1 readAt after result live continued
          cases result with
          | error error => exact refined
          | ok value => cases value <;> exact refined

theorem retained_root_history_authority (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (frames : ReapCellFrames io children identity)
    (startupChild : IO.Process.Child PipedConfig) (samePid : startupChild.pid = pid)
    (sameIdentity : names.child startupChild = identity)
    (initial : ResourceState) (after : ResourceState × Option RootEffects.Observation)
    (owned : initial.kernel.currentPid pid = some identity) (unreaped : initial.kernel.rootReaped identity = false)
    (source : owner.RootProducersControl (fun wait poll =>
      ∃ history : RootHistory io roots wait poll (RootEffects.pollChecked startupChild) (initial, none) after,
        history.ReapExclusive identity)) : RootCacheInvariant pid identity after.1 after.2 := by
  have producers := retained_root_producers_preserve_authority names io native children owner pid identity lease control frames
  obtain ⟨history, exclusive⟩ := source
  exact RootHistory.preserves_authority io roots pid identity _ _ _ producers.1 producers.2
    (fun before after result initial ran => by
      have refined := poll_sample_refines names io native startupChild pid identity samePid sameIdentity before after result initial ran
      cases result with
      | error error => exact refined
      | ok value => cases value <;> exact refined)
    (initial, none) after ⟨owned, unreaped⟩ history exclusive

theorem retained_root_history_knowledge (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : owner.ChildCell (ChildRetirement.ReadControlInvariant names io children pid identity lease))
    (startupChild : IO.Process.Child PipedConfig) (samePid : startupChild.pid = pid)
    (sameIdentity : names.child startupChild = identity)
    (initial : ResourceState) (after : ResourceState × Option RootEffects.Observation)
    (history : owner.RootProducersControl (fun wait poll =>
      RootHistory io roots wait poll (RootEffects.pollChecked startupChild) (initial, none) after)) :
    RootKnowledgeInvariant pid identity after.1 after.2 := by
  have producers := retained_root_producers_refine names io native children owner pid identity lease control
  apply RootHistory.preserves io roots pid identity _ _ _ producers.1 producers.2
    (fun before after observation executed => by
      obtain ⟨pidEq, reaped⟩ := poll_io_refines_reaping names io native startupChild observation before after executed
      exact ⟨pidEq.trans samePid, sameIdentity ▸ reaped⟩)
    (initial, none) after (by intro observation impossible; cases impossible) history

theorem retained_root_observation_refines
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (childMemory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (rootMemory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (children : owner.ChildCell (ChildRetirement.ReadControlInvariant names io childMemory pid identity lease))
    (roots : owner.RootControl (fun mutex _ =>
      (∀ world state, rootMemory.contents mutex world state → RootKnowledgeInvariant pid identity world state) ∧
      (∀ first last, rootMemory.leave mutex first last → ResourceAdvance [] first last)))
    (before after : ResourceState) (observation : RootEffects.Observation)
    (execution : owner.ObservesRoot io before (.ok observation) after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  obtain ⟨first, last, initial, final, _, left, initialCell, _, ran⟩ := rootMemory.lock_inv execution
  obtain ⟨_, result⟩ := root_cache_refines_knowledge io rootMemory pid identity _
    (fun first last observation sampled =>
      retained_root_sample_refines names io native childMemory owner pid identity lease children first last observation sampled)
    (first, initial) (last, final) (.ok observation) (roots.1 first initial initialCell) ran
  obtain ⟨same, reaped⟩ := result observation rfl
  exact ⟨same, (roots.2 last after left).kernel.reaped identity reaped⟩

structure RetainedChildControl (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat) where
  native : RootBoundary names io
  childMemory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io
  rootMemory : Memory.Boundary (Option RootEffects.Observation) ResourceState io
  childIO : MonadSemantics IO ChildRetirement.State
  childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State
  childLocking : ChildRetirement.LockBoundary io childAtomic
  childCatching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic
  readable : owner.ChildCell (ChildRetirement.ReadControlInvariant names io childMemory pid identity lease)
  roots : owner.RootControl (fun mutex _ =>
    (∀ world state, rootMemory.contents mutex world state → RootKnowledgeInvariant pid identity world state) ∧
    (∀ first last, rootMemory.leave mutex first last → ResourceAdvance [] first last))
  releasable : owner.ChildReleaseControl (fun children released closeHandle _ =>
    ChildRetirement.ControlInvariant names io childIO childAtomic childLocking pid identity lease children released closeHandle)

theorem retained_child_settlement_refines (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : RetainedChildControl names io owner pid identity lease)
    (before after : ResourceState) (result : Σ root : RootEffects.Observation, StdinEffects.Receipt root.pid)
    (execution : owner.SettlesChild io before (.ok result) after) :
    result.1.pid = pid ∧ after.kernel.rootReaped identity = true ∧ after.retired lease = true := by
  obtain ⟨middle, child, observed, released, _⟩ := settled_child_provenance io owner before after result execution
  obtain ⟨same, reaped⟩ := retained_root_observation_refines names io control.native control.childMemory control.rootMemory
    owner pid identity lease control.readable control.roots before middle result.1 observed
  have frame := retained_child_release_frame names io control.childIO control.childAtomic control.childLocking control.childCatching
    owner pid identity lease control.releasable middle after child released
  have retired := retained_child_release_refines names io control.childIO control.childAtomic control.childLocking control.childCatching
    owner pid identity lease control.releasable middle after child released
  exact ⟨same, frame.kernel.reaped identity reaped, retired.2⟩

theorem retained_root_ready_source (io : MonadSemantics IO world)
    (memory : Memory.Boundary (Option RootEffects.Observation) world io)
    (owner : LaunchCleanupOwner) :
    owner.RootCallbacksControl (fun _ ready => ∀ before after,
      io.execute ready before true after → ∃ acquired observation,
        owner.RootControl (fun mutex _ => memory.enter mutex before acquired ∧
          memory.contents mutex acquired (some observation) ∧ memory.leave mutex acquired after)) := by
  intro before after execution
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  obtain ⟨permitted, unchanged⟩ := io.pure_inv returned
  cases unchanged
  cases cached with
  | none => cases permitted
  | some cached =>
    cases cached with
    | none => cases permitted
    | some observation =>
      obtain ⟨first, last, initial, final, entered, left, initialCell, _, ran⟩ := memory.try_lock_inv read
      obtain ⟨same, unchanged⟩ := memory.get_inv ran
      have sameWorld := congrArg Prod.fst unchanged
      dsimp only at sameWorld
      subst last
      exact ⟨first, observation, entered, same ▸ initialCell, left⟩

theorem retained_root_ready_from_knowledge (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity : Nat)
    (source : owner.RootControl (fun mutex _ =>
      (∀ world observation, memory.contents mutex world (some observation) →
        RootKnowledgeInvariant pid identity world (some observation)) ∧
      (∀ first last, memory.leave mutex first last → ResourceAdvance [] first last))) :
    owner.RootCallbacksControl (fun _ ready => ∀ before after,
      io.execute ready before true after → after.kernel.rootReaped identity = true) := by
  intro before after execution
  obtain ⟨acquired, observation, _, contents, left⟩ :=
    retained_root_ready_source io memory owner before after execution
  have known := source.1 acquired observation contents observation rfl
  exact (source.2 acquired after left).kernel.reaped identity known.2

theorem retained_root_ready_refines (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (owner : LaunchCleanupOwner) (pid : UInt32) (identity lease : Nat)
    (control : RetainedChildControl names io owner pid identity lease) :
    owner.RootCallbacksControl (fun _ ready => ∀ before after,
      io.execute ready before true after → after.kernel.rootReaped identity = true) := by
  exact retained_root_ready_from_knowledge io control.rootMemory owner pid identity
    ⟨fun world observation contents => control.roots.1 world (some observation) contents, control.roots.2⟩

theorem retained_callback_frames (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (native : RootBoundary names io) (lifted : BaseLiftBoundary base io)
    (polling : PollingFrameBoundary base)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io) (childFrames : CellFrames io children)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io) (rootFrames : CellFrames io roots)
    (owner : LaunchCleanupOwner) : owner.RootCallbacksControl (RegistrationEpoch.ScheduleFrames io) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro before after execution
    obtain ⟨polledAt, result, polled, returned⟩ := io.bind_inv execution
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    exact root_try_poll_frame io roots rootFrames _ _ (fun first last result sampled => by
      obtain ⟨childAt, child, readChild, continued⟩ := io.bind_inv sampled
      have childFrame := cell_try_get_frame io children childFrames _ first childAt child readChild
      cases child with
      | none => exact (io.pure_inv continued).2 ▸ childFrame
      | some child =>
        cases child with
        | none => exact (io.pure_inv continued).2 ▸ childFrame
        | some child =>
          have pollFrame : ResourceAdvance [] childAt last := by
            cases child with
            | piped child => exact poll_io_frame names io native child childAt last result continued
            | stdinClosePending child _ _ => exact poll_io_frame names io native child childAt last result continued
            | stdinClosed child _ => exact poll_io_frame names io native child childAt last result continued
          exact childFrame.trans [] _ _ _ pollFrame) before after result polled
  · intro before after result execution
    obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    exact cell_try_get_frame io roots rootFrames _ before after cached read
  · intro before after now execution
    exact polling.clock (lifted.lift_inv execution)
  · intro duration before after execution
    exact polling.sleep (lifted.lift_inv execution)

theorem retained_custody_read_frame (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner)
    (frames : owner.CustodyCell (fun cell _ => RefFrames cell io))
    (before after : ResourceState)
    (execution : owner.ReadsLocalCustody io before after) : ResourceAdvance [] before after :=
  frames.get execution

theorem retained_guarded_read_frame (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner)
    (frames : owner.CustodyCell (fun cell _ => RefFrames cell io))
    (registration : Guard.Registration.Registration) (before after : ResourceState)
    (execution : owner.ReadsGuardedCustody io registration before after) : ResourceAdvance [] before after :=
  frames.get execution

theorem retained_tentative_read_frame (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner)
    (frames : owner.CustodyCell (fun cell _ => RefFrames cell io))
    (registration : Guard.Registration.TentativeRegistration) (before after : ResourceState)
    (execution : owner.ReadsTentativeCustody io registration before after) : ResourceAdvance [] before after :=
  frames.get execution

/-- A worker's native origin and the resources transferred to that task. -/
structure WorkerCustody (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (worker : PumpEffects.Worker stream) where
  child : IO.Process.Child PipedConfig
  log : ProcessGuard.Posix.Fd
  lease : Nat
  sink : Option Sink
  endAction : Option (IO Unit)
  contain : IO Unit
  initial : ResourceState
  native : PumpBoundary names io sink endAction contain
  origin : tasks.origin worker.task (runPump child stream log sink endAction contain) initial
  transferred : ∀ before,
    tasks.begins worker.task (runPump child stream log sink endAction contain) initial before →
      before.descriptors log = some lease
  joined : ∀ before after, tasks.finishes worker.task before after → ResourceAdvance [] before after

def WorkerCustody.Retired {names : ResourceNames} {base : MonadSemantics BaseIO ResourceState}
    {io : MonadSemantics IO ResourceState} {tasks : TaskEffects.Boundary base io}
    {worker : PumpEffects.Worker stream} (custody : WorkerCustody names base io tasks worker)
    (delivered : PumpEffects.Delivered stream) (after : ResourceState) : Prop :=
  delivered.rootPid = custody.child.pid ∧ delivered.log = custody.log ∧
    after.eof (names.handle (PumpEffects.source custody.child stream)) = true ∧
    after.synced custody.lease = true ∧ after.retired custody.lease = true

theorem WorkerCustody.wait_refines
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (worker : PumpEffects.Worker stream) (custody : WorkerCustody names base io tasks worker)
    (before after : ResourceState) (delivered : PumpEffects.Delivered stream)
    (execution : io.execute (PumpEffects.waitWorker worker) before (.ok delivered) after) :
    custody.Retired delivered after :=
  waitWorker_io_refines_retirement names base io runtime lifted tasks custody.child stream custody.log
    custody.sink custody.endAction custody.contain custody.native custody.lease worker custody.initial
    before after delivered custody.origin custody.transferred
    (fun workerAfter finished => custody.joined workerAfter after finished) execution

/-- Both real output tasks have drained, synced, and retired their original log leases. -/
theorem await_workers_refines_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (frames : TaskFrameBoundary base)
    (stdoutWorker : PumpEffects.Worker .stdout) (stderrWorker : PumpEffects.Worker .stderr)
    (stdoutCustody : WorkerCustody names base io tasks stdoutWorker)
    (stderrCustody : WorkerCustody names base io tasks stderrWorker)
    (timeout : Nat) (before after : ResourceState)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : io.execute (PumpEffects.awaitWorkers stdoutWorker stderrWorker timeout)
      before (.ok (stdout, stderr)) after) :
    stdoutCustody.Retired stdout after ∧ stderrCustody.Retired stderr after := by
  obtain ⟨joinsBefore, between, joinedOut, joinedErr⟩ :=
    await_workers_io_provenance io runtime stdoutWorker stderrWorker timeout before after stdout stderr execution
  obtain ⟨root, log, eof, sync, closed⟩ :=
    stdoutCustody.wait_refines names base io runtime lifted tasks stdoutWorker
      joinsBefore between stdout joinedOut
  have advance := waitWorker_success_frame base io lifted frames stderrWorker between after stderr joinedErr
  exact ⟨⟨root, log, advance.eof _ eof, advance.synced _ sync, advance.retired _ closed⟩,
    stderrCustody.wait_refines names base io runtime lifted tasks stderrWorker between after stderr joinedErr⟩

def PumpRetired (source lease : Nat) (state : ResourceState) : Prop :=
  state.eof source = true ∧ state.synced lease = true ∧ state.retired lease = true

def PairedPumpInvariant (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (stdoutSource stdoutLease stderrSource stderrLease : Nat)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) : Prop :=
  ∃ stdoutCustody : WorkerCustody names base io tasks stdout,
    ∃ stderrCustody : WorkerCustody names base io tasks stderr,
      stdoutCustody.lease = stdoutLease ∧ stderrCustody.lease = stderrLease ∧
      names.handle (PumpEffects.source stdoutCustody.child .stdout) = stdoutSource ∧
      names.handle (PumpEffects.source stderrCustody.child .stderr) = stderrSource

def WorkerInvariant (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (source lease : Nat) (worker : PumpEffects.Worker stream) : Prop :=
  ∃ custody : WorkerCustody names base io tasks worker,
    custody.lease = lease ∧ names.handle (PumpEffects.source custody.child stream) = source

theorem start_published_has_native_origin (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (stream : OutputStream)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) world io)
    (child : IO.Process.Child PipedConfig) (log : ProcessGuard.Posix.Fd)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream)))
    (before after : world) (worker : PumpEffects.Worker stream)
    (execution : io.execute (PumpEffects.startPublished child stream log sink endAction contain destination)
      before worker after) :
    worker.rootPid = child.pid ∧ worker.log = log ∧
      tasks.origin worker.task (runPump child stream log sink endAction contain) before ∧
      memory.contents destination after (some worker) := by
  obtain ⟨startedAt, started, ran, continued⟩ := io.bind_inv execution
  obtain ⟨publishedAt, published, stored, returned⟩ := io.bind_inv continued
  cases published
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases same
  cases unchanged
  obtain ⟨sameRoot, sameLog, origin⟩ := startWorker_io_has_origin base io tasks child stream log sink endAction contain
    before startedAt worker (lifted.lift_inv ran)
  exact ⟨sameRoot, sameLog, origin, memory.set_inv stored⟩

def WorkerOriginAt (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (tasks : TaskEffects.Boundary base io) (references : (cell : Type) → Memory.RefBoundary cell world io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (stream : OutputStream)
    (worker : PumpEffects.Worker stream) (startedAt publishedAt : world) : Prop :=
  owner.PumpCell stream (fun log destination => ∃ sink endAction contain,
    worker.rootPid = child.pid ∧ worker.log = log ∧
      tasks.origin worker.task (runPump child stream log sink endAction contain) startedAt ∧
      (references _).contents destination publishedAt (some worker) ∧
      owner.ContainmentAction (fun action => contain = action) ∧
      io.execute (PumpEffects.startPublished child stream log sink endAction contain destination)
        startedAt worker publishedAt)

def LaunchSource (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (tasks : TaskEffects.Boundary base io) (memory : (cell : Type) → Memory.Boundary cell world io)
    (references : (cell : Type) → Memory.RefBoundary cell world io) (launcher : Launcher) (handle : Handle) : Prop :=
  ∃ (child : IO.Process.Child PipedConfig) (name : String) (owner : LaunchCleanupOwner)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (registration : Guard.Registration.Registration)
    (coreBefore spawnAfter stdoutBefore stderrBefore completedBefore : world),
    (∃ (arguments : IO.Process.SpawnArgs) (before : world), io.execute
      (IO.Process.spawn {arguments with stdin := .piped, stdout := .piped, stderr := .piped}) before child spawnAfter) ∧
    owner.CreatedResources io ∧
    owner.BeforeSpawn io child coreBefore spawnAfter ∧
    owner.BeforeWorkers io child spawnAfter stdoutBefore ∧
    InitialCellFacts io memory references owner child ∧
    WorkerOriginAt base io tasks references owner child .stdout stdout stdoutBefore stderrBefore ∧
    WorkerOriginAt base io tasks references owner child .stderr stderr stderrBefore completedBefore ∧
    (∃ completedAfter, owner.CompletesPostSpawn io launcher child name stdout stderr completedBefore handle completedAfter) ∧
    owner.StartupControl (fun directory roots =>
      ∃ (startupBefore startupAfter readAt gateBefore gateAfter : world) (timeout : Nat)
        (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
        (registrar : Guard.Registration.Registrar)
        (checked : {result : Except Error Bool // ∃ trace, Executes (ReadyEffects.program directory name child.pid) trace result}),
        io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout)
          startupBefore (.ok ready) startupAfter ∧
        io.execute (ReadyEffects.checked directory name child.pid) readAt checked startupAfter ∧ checked.val = .ok true ∧
        GateEffects.Runs io registrar child owner directory name ready group gateBefore registration gateAfter ∧
        group.value = child.pid ∧ registration.processGroup = group ∧
        registration.ClientProperty (· = launcher.client) ∧
        (∃ before after, registration.ReleaseCell (fun mutex => (memory _).contents mutex after none ∧
          ∀ previous, ¬ (memory _).contents mutex before previous))) ∧
    handle.LaunchedFrom owner registration stdout stderr

theorem launch_success_has_native_origins (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : (cell : Type) → Memory.Boundary cell world io)
    (references : (cell : Type) → Memory.RefBoundary cell world io)
    (allocation : ∀ cell, Memory.AllocationBoundary cell world io (memory cell))
    (refAllocation : ∀ cell, Memory.RefAllocationBoundary cell world io (references cell))
    (launcher : Launcher) (spec : Spec) (before after : world) (handle : Handle)
    (execution : io.execute (launcher.launch spec) before (.ok handle) after) :
    LaunchSource base io tasks memory references launcher handle := by
  obtain ⟨_, coreBefore, retained, _, core⟩ := launch_success_core io catching launcher spec before after handle execution
  obtain ⟨spawnBefore, spawnAfter, storedBefore, startedBefore, arguments, child, name, owner,
    spawned, publishedOwner, started, created, beforeSpawn, initialized⟩ := launch_core_starts_post_spawn io catching launcher retained coreBefore after handle core
  have initial := initialized_cells_have_initial_contents io memory references allocation refAllocation owner child spawnAfter storedBefore initialized
  obtain ⟨stdoutBefore, stderrBefore, completedBefore, stdout, stderr, stdoutSink, stdoutEnd, stderrSink, contain,
    targetRan, containEq, stdoutRan, stderrRan, completed⟩ := starts_post_spawn_source io owner launcher child name startedBefore after handle started
  have stdoutOrigin := start_published_has_native_origin base io lifted tasks .stdout (references _) child _ stdoutSink stdoutEnd contain
    _ stdoutBefore stderrBefore stdout stdoutRan
  have stderrOrigin := start_published_has_native_origin base io lifted tasks .stderr (references _) child _ stderrSink none contain
    _ stderrBefore completedBefore stderr stderrRan
  obtain ⟨startupBefore, startupAfter, gateBefore, gateAfter, timeout, ready, group, registrar, registration,
    startup, gated, sameClient, launched⟩ := post_spawn_source io owner launcher child name stdout stderr completedBefore after handle completed
  obtain ⟨readAt, checked, read, positive⟩ := startup_io_provenance io runtime child _ name stdout stderr _ timeout
    startupBefore startupAfter ready startup
  obtain ⟨identity, processGroup, client, initializedRelease⟩ := gate_io_retains_initialized_authority io catching throwing
    (memory _) (memory _) (allocation _) registrar child owner _ name ready group gateBefore gateAfter registration gated
  exact ⟨child, name, owner, stdout, stderr, registration, coreBefore, spawnAfter, stdoutBefore, stderrBefore, completedBefore,
    ⟨arguments, spawnBefore, spawned⟩, created, beforeSpawn,
    ⟨storedBefore, startedBefore, retained, initialized.2.1, publishedOwner, targetRan⟩, initial,
    ⟨stdoutSink, stdoutEnd, contain, stdoutOrigin.1, stdoutOrigin.2.1, stdoutOrigin.2.2.1, stdoutOrigin.2.2.2, containEq, stdoutRan⟩,
    ⟨stderrSink, none, contain, stderrOrigin.1, stderrOrigin.2.1, stderrOrigin.2.2.1, stderrOrigin.2.2.2, containEq, stderrRan⟩,
    ⟨after, completed⟩,
    ⟨startupBefore, startupAfter, readAt, gateBefore, gateAfter, timeout, ready, group, registrar, checked,
      startup, read, positive, gated, identity, processGroup, sameClient ▸ client, initializedRelease⟩, launched⟩

structure WorkerLaunchResources (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : ProcessGuard.Posix.Fd) (lease : Nat)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit) where
  native : PumpBoundary names io sink endAction contain
  transfer : ∀ task initial before,
    tasks.origin task (runPump child stream log sink endAction contain) initial →
    initial.descriptors log = some lease →
    tasks.begins task (runPump child stream log sink endAction contain) initial before →
      before.descriptors log = some lease
  join : ∀ (task : Task (Except IO.Error (Except Error (PumpEffects.Success stream)))) before after,
    tasks.finishes task before after → ResourceAdvance [] before after

theorem start_published_refines_worker_ownership
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io) (stream : OutputStream)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (child : IO.Process.Child PipedConfig) (log : ProcessGuard.Posix.Fd) (lease : Nat)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (control : WorkerLaunchResources names base io tasks child stream log lease sink endAction contain)
    (destination : IO.Ref (Option (PumpEffects.Worker stream)))
    (before after : ResourceState) (worker : PumpEffects.Worker stream)
    (owned : before.descriptors log = some lease)
    (execution : io.execute (PumpEffects.startPublished child stream log sink endAction contain destination)
      before worker after) :
    memory.contents destination after (some worker) ∧
      WorkerInvariant names base io tasks (names.handle (PumpEffects.source child stream)) lease worker := by
  obtain ⟨_, _, origin, published⟩ := start_published_has_native_origin base io lifted tasks stream memory
    child log sink endAction contain destination before after worker execution
  refine ⟨published, {
    child := child
    log := log
    lease := lease
    sink := sink
    endAction := endAction
    contain := contain
    initial := before
    native := control.native
    origin := origin
    transferred := fun first began => control.transfer worker.task before first origin owned began
    joined := fun first last finished => control.join worker.task first last finished
  }, rfl, rfl⟩

inductive WorkerHistory (io : MonadSemantics IO ResourceState)
    (child : IO.Process.Child PipedConfig) (stream : OutputStream) (log : ProcessGuard.Posix.Fd) (lease : Nat)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (destination : IO.Ref (Option (PumpEffects.Worker stream))) :
    (ResourceState × Option (PumpEffects.Worker stream)) → Prop where
  | initial : WorkerHistory io child stream log lease sink endAction contain destination (initial, none)
  | publish : WorkerHistory io child stream log lease sink endAction contain destination (before, previous) →
      before.descriptors log = some lease →
      io.execute (PumpEffects.startPublished child stream log sink endAction contain destination) before worker after →
      WorkerHistory io child stream log lease sink endAction contain destination (after, some worker)
  | ambient : WorkerHistory io child stream log lease sink endAction contain destination (before, worker) →
      WorkerHistory io child stream log lease sink endAction contain destination (after, worker)

theorem WorkerHistory.preserves
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io) (stream : OutputStream)
    (memory : Memory.RefBoundary (Option (PumpEffects.Worker stream)) ResourceState io)
    (child : IO.Process.Child PipedConfig) (log : ProcessGuard.Posix.Fd) (lease : Nat)
    (sink : Option Sink) (endAction : Option (IO Unit)) (contain : IO Unit)
    (control : WorkerLaunchResources names base io tasks child stream log lease sink endAction contain)
    (destination : IO.Ref (Option (PumpEffects.Worker stream)))
    (state : ResourceState × Option (PumpEffects.Worker stream))
    (history : WorkerHistory io child stream log lease sink endAction contain destination state) :
    ∀ worker, state.2 = some worker →
      WorkerInvariant names base io tasks (names.handle (PumpEffects.source child stream)) lease worker := by
  induction history with
  | initial => intro worker impossible; cases impossible
  | publish previous owned published ih =>
    intro worker same
    cases Option.some.inj same
    exact (start_published_refines_worker_ownership names base io lifted tasks stream memory child log lease sink endAction contain
      control destination _ _ _ owned published).2
  | ambient previous ih => exact ih

def RetainedPumpInvariant (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (tasks : TaskEffects.Boundary base io)
    (stdoutMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stdout)) ResourceState io)
    (stderrMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stderr)) ResourceState io)
    (owner : LaunchCleanupOwner) (stdoutSource stdoutLease stderrSource stderrLease : Nat) : Prop :=
  owner.WorkerCells (fun stdout stderr =>
    (∀ world worker, stdoutMemory.contents stdout world (some worker) →
      WorkerInvariant names base io tasks stdoutSource stdoutLease worker) ∧
    (∀ world worker, stderrMemory.contents stderr world (some worker) →
      WorkerInvariant names base io tasks stderrSource stderrLease worker))

theorem retained_pumps_refine_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io) (frames : TaskFrameBoundary base)
    (stdoutMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stdout)) ResourceState io)
    (stderrMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stderr)) ResourceState io)
    (owner : LaunchCleanupOwner) (stdoutSource stdoutLease stderrSource stderrLease : Nat)
    (control : RetainedPumpInvariant names base io tasks stdoutMemory stderrMemory owner
      stdoutSource stdoutLease stderrSource stderrLease)
    (before after : ResourceState) (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : owner.SettlesPumps io before (.ok (stdout, stderr)) after) :
    PumpRetired stdoutSource stdoutLease after ∧ PumpRetired stderrSource stderrLease after := by
  obtain ⟨stdoutAt, stderrAt, stdoutWorker, stderrWorker, timeout, readOut, readErr, awaited⟩ :=
    retained_pumps_source io owner before after stdout stderr execution
  obtain ⟨stdoutCustody, outLease, outSource⟩ := control.1 stdoutAt stdoutWorker (stdoutMemory.get_inv readOut)
  obtain ⟨stderrCustody, errLease, errSource⟩ := control.2 stderrAt stderrWorker (stderrMemory.get_inv readErr)
  obtain ⟨⟨_, _, outEOF, outSync, outClosed⟩, ⟨_, _, errEOF, errSync, errClosed⟩⟩ :=
    await_workers_refines_retirement names base io runtime lifted tasks frames stdoutWorker stderrWorker
      stdoutCustody stderrCustody timeout stderrAt after stdout stderr awaited
  exact ⟨⟨outSource ▸ outEOF, outLease ▸ outSync, outLease ▸ outClosed⟩,
    errSource ▸ errEOF, errLease ▸ errSync, errLease ▸ errClosed⟩

theorem retained_pumps_frame (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskFrameBoundary base) (polling : PollingFrameBoundary base)
    (stdoutFrames : RefFrames (Option (PumpEffects.Worker .stdout)) io)
    (stderrFrames : RefFrames (Option (PumpEffects.Worker .stderr)) io)
    (owner : LaunchCleanupOwner) (before after : ResourceState)
    (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : owner.SettlesPumps io before (.ok (stdout, stderr)) after) : ResourceAdvance [] before after := by
  obtain ⟨stdoutAt, stderrAt, stdoutWorker, stderrWorker, timeout, readOut, readErr, awaited⟩ :=
    retained_pumps_source io owner before after stdout stderr execution
  exact (stdoutFrames.get readOut).trans [] _ _ _ ((stderrFrames.get readErr).trans [] _ _ _
    (await_workers_frame base io runtime lifted tasks polling stdoutWorker stderrWorker timeout
      stderrAt after (.ok (stdout, stderr)) awaited))

theorem managed_pumps_refine_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskEffects.Boundary base io) (frames : TaskFrameBoundary base)
    (handle : Handle) (stdoutSource stdoutLease stderrSource stderrLease : Nat)
    (control : handle.PumpWorkers
      (PairedPumpInvariant names base io tasks stdoutSource stdoutLease stderrSource stderrLease))
    (before after : ResourceState) (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : handle.SettlesCustodyAndPumps io before stdout stderr after) :
    PumpRetired stdoutSource stdoutLease after ∧ PumpRetired stderrSource stderrLease after := by
  obtain ⟨_, _, joinsBefore, between, _, joined⟩ := managed_pumps_provenance io runtime handle before after stdout stderr execution
  obtain ⟨stdoutCustody, stderrCustody, outLease, errLease, outSource, errSource⟩ := control
  obtain ⟨_, _, outEOF, outSync, outClosed⟩ :=
    stdoutCustody.wait_refines names base io runtime lifted tasks _ joinsBefore between stdout joined.1
  obtain ⟨_, _, errEOF, errSync, errClosed⟩ :=
    stderrCustody.wait_refines names base io runtime lifted tasks _ between after stderr joined.2
  have advance := waitWorker_success_frame base io lifted frames _ between after stderr joined.2
  exact ⟨⟨outSource ▸ advance.eof _ outEOF, outLease ▸ advance.synced _ outSync,
    outLease ▸ advance.retired _ outClosed⟩, errSource ▸ errEOF, errLease ▸ errSync, errLease ▸ errClosed⟩

theorem PumpRetired.advance (source lease : Nat) (before after : ResourceState)
    (retired : PumpRetired source lease before) (frame : ResourceAdvance [] before after) :
    PumpRetired source lease after :=
  ⟨frame.eof _ retired.1, frame.synced _ retired.2.1, frame.retired _ retired.2.2⟩

/-- The production finalizer retires stdin, both pumped logs, and its private runtime directory. -/
theorem managed_finish_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (catching : CatchBoundary IO io) (lifted : BaseLiftBoundary base io)
    (tasks : TaskEffects.Boundary base io) (taskFrames : TaskFrameBoundary base)
    (childIO : MonadSemantics IO ChildRetirement.State)
    (childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State)
    (childLocking : ChildRetirement.LockBoundary io childAtomic)
    (childCatching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic)
    (supervisorMemory : Memory.Boundary Model.Managed.State ResourceState io)
    (supervisorFrames : CellFrames io supervisorMemory)
    (handle : Handle) (pid : UInt32) (identity stdinLease directoryLease : Nat)
    (stdoutSource stdoutLease stderrSource stderrLease : Nat)
    (children : handle.ChildReleaseControl (fun children released closeHandle _ =>
      ChildRetirement.ControlInvariant names io childIO childAtomic childLocking pid identity stdinLease
        children released closeHandle))
    (directory : handle.RuntimeControl (fun descriptor readyName closeDescriptor mutex =>
      ∃ memory, DirectoryControlInvariant io descriptor directoryLease readyName closeDescriptor mutex memory))
    (pumps : handle.PumpWorkers
      (PairedPumpInvariant names base io tasks stdoutSource stdoutLease stderrSource stderrLease))
    (root : RootEffects.Observation) (retained : Option Error) (before after : ResourceState) (completion : Completion)
    (execution : handle.Finishes io root retained before completion after) :
    after.retired stdinLease = true ∧ PumpRetired stdoutSource stdoutLease after ∧
      PumpRetired stderrSource stderrLease after ∧
      handle.RuntimeControl (fun _ readyName _ _ => DirectoryRetired directoryLease readyName after) := by
  obtain ⟨_, bodyAfter, runtimeAfter, childAfter, stdout, stderr, child,
    bodyRan, runtimeRan, childRan, _, _, _, _, _, _, _, _, _, drained⟩ :=
    managed_finish_provenance io catching handle root retained before after completion execution
  have runtimeFrame := managed_runtime_release_frame io runtime handle directoryLease directory bodyAfter runtimeAfter runtimeRan
  have childFrame := managed_child_release_frame names io childIO childAtomic childLocking childCatching
    handle pid identity stdinLease children runtimeAfter childAfter child childRan
  have finalFrame := supervisor_drain_frame io supervisorMemory supervisorFrames handle childAfter after drained
  have afterRuntime := ResourceAdvance.trans [] _ _ _ childFrame finalFrame
  have afterBody := ResourceAdvance.trans [] _ _ _ runtimeFrame afterRuntime
  have stdin := managed_child_release_refines names io childIO childAtomic childLocking childCatching
    handle pid identity stdinLease children runtimeAfter childAfter child childRan
  obtain ⟨stdoutRetired, stderrRetired⟩ := managed_pumps_refine_retirement names base io runtime lifted tasks taskFrames
    handle stdoutSource stdoutLease stderrSource stderrLease pumps before bodyAfter stdout stderr bodyRan
  obtain ⟨ready, temporary, closed⟩ :=
    managed_runtime_release_refines io runtime handle directoryLease directory bodyAfter runtimeAfter runtimeRan
  exact ⟨finalFrame.retired _ stdin.2,
    stdoutRetired.advance stdoutSource stdoutLease bodyAfter after afterBody,
    stderrRetired.advance stderrSource stderrLease bodyAfter after afterBody,
    afterRuntime.missing _ _ ready, afterRuntime.missing _ _ temporary, afterRuntime.retired _ closed⟩

structure LocalResources where
  pid : UInt32
  identity : Nat
  stdin : Nat
  directory : Nat
  stdoutSource : Nat
  stdoutLog : Nat
  stderrSource : Nat
  stderrLog : Nat

structure RetainedLocalControl (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) (resources : LocalResources) where
  wire : WireResourceFrames.Control io
  lifted : BaseLiftBoundary base io
  tasks : TaskEffects.Boundary base io
  taskFrames : TaskFrameBoundary base
  polling : PollingFrameBoundary base
  child : RetainedChildControl names io owner resources.pid resources.identity resources.stdin
  childFrames : CellFrames io child.childMemory
  rootFrames : CellFrames io child.rootMemory
  custodyMemory : Memory.Boundary Model.GuardedGroup.State ResourceState io
  custodyFrames : CellFrames io custodyMemory
  releaseMemory : Memory.Boundary Guard.Registration.Registration.ReleaseCache ResourceState io
  releaseFrames : CellFrames io releaseMemory
  abortMemory : Memory.Boundary RegistrationEpoch.AbortCache ResourceState io
  abortFrames : CellFrames io abortMemory
  custodyCatching : CatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custodyMemory.atomic
  custodyCellFrames : owner.CustodyCell (fun cell _ => RefFrames cell io)
  stdoutMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stdout)) ResourceState io
  stderrMemory : Memory.RefBoundary (Option (PumpEffects.Worker .stderr)) ResourceState io
  stdoutFrames : RefFrames (Option (PumpEffects.Worker .stdout)) io
  stderrFrames : RefFrames (Option (PumpEffects.Worker .stderr)) io
  pumps : RetainedPumpInvariant names base io tasks stdoutMemory stderrMemory owner
    resources.stdoutSource resources.stdoutLog resources.stderrSource resources.stderrLog
  directory : owner.RuntimeControl (fun descriptor readyName closeDescriptor mutex =>
    ∃ memory, DirectoryControlInvariant io descriptor resources.directory readyName closeDescriptor mutex memory)
  target : owner.TargetControl (fun cell _ _ =>
    ∃ memory : Memory.Boundary cell ResourceState io, CellFrames io memory)

theorem RetainedLocalControl.custody_frame (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) (resources : LocalResources)
    (control : RetainedLocalControl names base io owner resources)
    (before after : ResourceState) (result : LaunchCustodyReceipt)
    (execution : owner.SettlesCustody io before (.ok result) after) : ResourceAdvance [] before after := by
  rcases settled_custody_provenance io owner before after result execution with localRead | guarded | tentative
  · exact retained_custody_read_frame io owner control.custodyCellFrames before after localRead
  · obtain ⟨registration, readAt, terminatedAt, receipt, read, terminated, released⟩ := guarded
    have readFrame := retained_guarded_read_frame io owner control.custodyCellFrames registration before readAt read
    have schedule := retained_callback_frames names base io control.child.native control.lifted control.polling
      control.child.childMemory control.childFrames control.child.rootMemory control.rootFrames owner
    have terminatedFrame := RegistrationEpoch.terminate_observing_root_frame io control.wire
      control.custodyMemory control.custodyFrames control.releaseMemory control.releaseFrames control.custodyCatching
      registration _ _ schedule readAt terminatedAt terminated
    have releasedFrame := RegistrationEpoch.release_receipt_frame io control.custodyMemory control.custodyFrames
      control.releaseMemory control.releaseFrames registration terminatedAt after receipt released
    exact readFrame.trans [] _ _ _ (terminatedFrame.trans [] _ _ _ releasedFrame)
  · obtain ⟨registration, readAt, abortedAt, receipt, read, aborted, released⟩ := tentative
    have readFrame := retained_tentative_read_frame io owner control.custodyCellFrames registration before readAt read
    have abortedFrame := RegistrationEpoch.abort_frame io control.wire control.custodyMemory control.custodyFrames
      control.abortMemory control.abortFrames registration readAt abortedAt aborted
    have releasedFrame := RegistrationEpoch.abort_receipt_frame io control.custodyMemory control.custodyFrames
      control.abortMemory control.abortFrames registration abortedAt after receipt released
    exact readFrame.trans [] _ _ _ (abortedFrame.trans [] _ _ _ releasedFrame)

def RetainedLocalRetired (owner : LaunchCleanupOwner) (resources : LocalResources) (state : ResourceState) : Prop :=
  state.kernel.rootReaped resources.identity = true ∧ state.retired resources.stdin = true ∧
    PumpRetired resources.stdoutSource resources.stdoutLog state ∧ PumpRetired resources.stderrSource resources.stderrLog state ∧
    owner.RuntimeControl (fun _ readyName _ _ => DirectoryRetired resources.directory readyName state)

theorem RetainedLocalRetired.advance (owner : LaunchCleanupOwner) (resources : LocalResources)
    (before after : ResourceState) (retired : RetainedLocalRetired owner resources before)
    (frame : ResourceAdvance [] before after) : RetainedLocalRetired owner resources after := by
  obtain ⟨reaped, stdin, stdout, stderr, ready, temporary, directory⟩ := retired
  exact ⟨frame.kernel.reaped _ reaped, frame.retired _ stdin, stdout.advance _ _ _ _ frame,
    stderr.advance _ _ _ _ frame, frame.missing _ _ ready, frame.missing _ _ temporary, frame.retired _ directory⟩

theorem retained_settlement_local_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) (resources : LocalResources)
    (control : RetainedLocalControl names base io owner resources)
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : owner.SettlesResources io before (.ok completion) after) :
    RetainedLocalRetired owner resources after := by
  obtain ⟨childAfter, custodyAfter, pumpsAfter, runtimeAfter, child, childRan, custodyRan, pumpsRan, runtimeRan, targetRan, _⟩ :=
    settled_resources_provenance io owner before after completion execution
  obtain ⟨_, reaped, stdin⟩ := retained_child_settlement_refines names io owner resources.pid resources.identity resources.stdin
    control.child before childAfter child childRan
  have custodyFrame := control.custody_frame names base io owner resources childAfter custodyAfter completion.custody custodyRan
  have pumpsFrame := retained_pumps_frame base io control.wire.runtime control.lifted control.taskFrames control.polling
    control.stdoutFrames control.stderrFrames owner custodyAfter pumpsAfter completion.stdout completion.stderr pumpsRan
  have directoryFrame := retained_runtime_release_frame io control.wire.runtime owner resources.directory control.directory
    pumpsAfter runtimeAfter runtimeRan
  have targetFrame := retained_target_inactivation_frame io owner control.target runtimeAfter after targetRan
  have afterPumps := directoryFrame.trans [] _ _ _ targetFrame
  have afterChild := custodyFrame.trans [] _ _ _ (pumpsFrame.trans [] _ _ _ afterPumps)
  obtain ⟨stdout, stderr⟩ := retained_pumps_refine_retirement names base io control.wire.runtime control.lifted control.tasks
    control.taskFrames control.stdoutMemory control.stderrMemory owner resources.stdoutSource resources.stdoutLog
    resources.stderrSource resources.stderrLog control.pumps custodyAfter pumpsAfter completion.stdout completion.stderr pumpsRan
  obtain ⟨ready, temporary, directory⟩ := retained_runtime_release_refines io control.wire.runtime owner resources.directory
    control.directory pumpsAfter runtimeAfter runtimeRan
  exact ⟨afterChild.kernel.reaped _ reaped, afterChild.retired _ stdin, stdout.advance _ _ _ _ afterPumps,
    stderr.advance _ _ _ _ afterPumps, targetFrame.missing _ _ ready, targetFrame.missing _ _ temporary,
    targetFrame.retired _ directory⟩

theorem retained_close_history_local_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) (resources : LocalResources)
    (control : RetainedLocalControl names base io owner resources)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io)
    (initial : ResourceState) (after : ResourceState × Option LaunchCompletion)
    (history : owner.CloseControl (fun action => Memory.History memory.atomic action
      (fun _ first last => ResourceAdvance [] first last) (initial, none) after)) :
    CompletionCacheInvariant (fun state _ => RetainedLocalRetired owner resources state) after.1 after.2 :=
  close_history_preserves_cache io memory owner (fun state _ => RetainedLocalRetired owner resources state)
    (retained_settlement_local_retirement names base io owner resources control)
    (fun _ first last => ResourceAdvance [] first last)
    (fun _ before after initial frame completion same =>
      (initial completion same).advance owner resources before after frame)
    initial after history

/-- Cached and fresh successful close calls both discharge the retained local resources. -/
theorem retained_close_checked_local_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (owner : LaunchCleanupOwner) (resources : LocalResources)
    (control : RetainedLocalControl names base io owner resources)
    (memory : Memory.Boundary (Option LaunchCompletion) ResourceState io) (frames : CellFrames io memory)
    (cached : owner.CompletionCell (fun mutex => ∀ state value, memory.contents mutex state value →
      CompletionCacheInvariant (fun state _ => RetainedLocalRetired owner resources state) state value))
    (before after : ResourceState) (completion : LaunchCompletion)
    (execution : io.execute owner.closeChecked before (.ok completion) after) :
    RetainedLocalRetired owner resources after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    close_checked_has_locked_execution io memory owner before after completion execution
  have retired : RetainedLocalRetired owner resources last := by
    rcases close_body_cached_or_fresh io memory owner (first, initial) (last, final) completion ran with
      ⟨same, unchanged⟩ | ⟨settleBefore, settleAfter, _, settled, unchanged⟩
    · have cachedRetired := cached first initial locked.2.2.1 completion same
      have sameWorld := congrArg Prod.fst unchanged
      dsimp only at sameWorld
      exact sameWorld ▸ cachedRetired
    · have retired := retained_settlement_local_retirement names base io owner resources control settleBefore settleAfter completion settled
      have sameWorld := congrArg Prod.fst unchanged
      dsimp only at sameWorld
      exact sameWorld ▸ retired
  exact retired.advance owner resources last after (frames.leave _ _ _ locked.2.1)

def LocalRetired (handle : Handle) (resources : LocalResources) (state : ResourceState) : Prop :=
  state.retired resources.stdin = true ∧ PumpRetired resources.stdoutSource resources.stdoutLog state ∧
    PumpRetired resources.stderrSource resources.stderrLog state ∧
    handle.RuntimeControl (fun _ readyName _ _ => DirectoryRetired resources.directory readyName state)

structure ManagedLocalControl (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources) where
  runtime : Machine.LoopBoundary io
  catching : CatchBoundary IO io
  lifted : BaseLiftBoundary base io
  tasks : TaskEffects.Boundary base io
  taskFrames : TaskFrameBoundary base
  childIO : MonadSemantics IO ChildRetirement.State
  childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) ChildRetirement.State
  childLocking : ChildRetirement.LockBoundary io childAtomic
  childCatching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic
  supervisorMemory : Memory.Boundary Model.Managed.State ResourceState io
  supervisorFrames : CellFrames io supervisorMemory
  operationMemory : Memory.Boundary OperationState ResourceState io
  operationFrames : CellFrames io operationMemory
  children : handle.ChildReleaseControl (fun children released closeHandle _ =>
    ChildRetirement.ControlInvariant names io childIO childAtomic childLocking resources.pid resources.identity
      resources.stdin children released closeHandle)
  directory : handle.RuntimeControl (fun descriptor readyName closeDescriptor mutex =>
    ∃ memory, DirectoryControlInvariant io descriptor resources.directory readyName closeDescriptor mutex memory)
  pumps : handle.PumpWorkers
    (PairedPumpInvariant names base io tasks resources.stdoutSource resources.stdoutLog resources.stderrSource resources.stderrLog)

theorem ManagedLocalControl.finish
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedLocalControl names base io handle resources)
    (root : RootEffects.Observation) (retained : Option Error) (before after : ResourceState) (completion : Completion)
    (execution : handle.Finishes io root retained before completion after) : LocalRetired handle resources after :=
  managed_finish_local_retirement names base io control.runtime control.catching control.lifted control.tasks control.taskFrames
    control.childIO control.childAtomic control.childLocking control.childCatching control.supervisorMemory control.supervisorFrames
    handle resources.pid resources.identity resources.stdin resources.directory resources.stdoutSource resources.stdoutLog
    resources.stderrSource resources.stderrLog control.children control.directory control.pumps root retained before after completion execution

theorem LocalRetired.advance (handle : Handle) (resources : LocalResources) (before after : ResourceState)
    (retired : LocalRetired handle resources before) (frame : ResourceAdvance [] before after) :
    LocalRetired handle resources after := by
  obtain ⟨stdin, stdout, stderr, ready, temporary, directory⟩ := retired
  exact ⟨frame.retired _ stdin, stdout.advance _ _ _ _ frame, stderr.advance _ _ _ _ frame,
    frame.missing _ _ ready, frame.missing _ _ temporary, frame.retired _ directory⟩

/-- A returned public await success discharges the concrete local resource leases. -/
theorem await_checked_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedLocalControl names base io handle resources)
    (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.awaitChecked before (.ok completion) after) : LocalRetired handle resources after := by
  obtain ⟨first, last, initial, root, retained, finishBefore, locked, finished, _⟩ :=
    await_checked_root_provenance io control.operationMemory handle before after completion execution
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources last after (control.operationFrames.leave _ last after locked.2.1)

theorem try_await_checked_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedLocalControl names base io handle resources)
    (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.tryAwaitChecked before (.ok (some completion)) after) : LocalRetired handle resources after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    try_await_checked_has_locked_execution io control.operationMemory handle before after completion execution
  obtain ⟨root, retained, finishBefore, finished, _, _⟩ :=
    try_await_body_root_provenance io control.operationMemory handle (first, initial) (last, final) completion ran
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources last after (control.operationFrames.leave _ last after locked.2.1)

theorem terminate_checked_local_retirement
    (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedLocalControl names base io handle resources)
    (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.terminateChecked before (.ok completion) after) : LocalRetired handle resources after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    terminate_checked_has_locked_execution io control.operationMemory handle before after completion execution
  obtain ⟨root, retained, finishBefore, finished, _⟩ :=
    terminate_body_finish_provenance io control.operationMemory handle (first, initial) (last, final) completion ran
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources last after (control.operationFrames.leave _ last after locked.2.1)

def RegistrationInvariant (io : MonadSemantics IO ResourceState)
    (registration : Guard.Registration.Registration) (identity lease : Nat) : Prop :=
  ∃ custody : Memory.Boundary Model.GuardedGroup.State ResourceState io,
    ∃ cache : Memory.Boundary Guard.Registration.Registration.ReleaseCache ResourceState io,
      CellFrames io custody ∧ CellFrames io cache ∧
        registration.ReleaseCell (fun mutex => ∀ state stored,
          cache.contents mutex state stored →
            RegistrationEpoch.CacheValid registration.token identity lease state stored)

theorem managed_custody_pumps_retired (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (lifted : BaseLiftBoundary base io) (tasks : TaskFrameBoundary base) (polling : PollingFrameBoundary base)
    (handle : Handle) (identity lease : Nat)
    (control : handle.RegistrationControl (fun registration => RegistrationInvariant io registration identity lease))
    (before after : ResourceState) (stdout : PumpEffects.Delivered .stdout) (stderr : PumpEffects.Delivered .stderr)
    (execution : handle.SettlesCustodyAndPumps io before stdout stderr after) :
    RegistrationEpoch.Retired identity lease after := by
  obtain ⟨receiptBefore, receiptAfter, timeout, ⟨receipt, read⟩, awaited⟩ :=
    managed_custody_pumps_source io handle before after stdout stderr execution
  obtain ⟨custody, cache, custodyFrames, cacheFrames, cached⟩ := control
  have retired := (RegistrationEpoch.release_receipt_refines_retirement io custody custodyFrames cache cacheFrames
    _ identity lease cached receiptBefore receiptAfter receipt read).2
  exact retired.advance identity lease receiptAfter after
    (await_workers_frame base io runtime lifted tasks polling _ _ timeout receiptAfter after (.ok (stdout, stderr)) awaited)

structure ManagedControl (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    extends ManagedLocalControl names base io handle resources where
  pidfdLease : Nat
  polling : PollingFrameBoundary base
  registration : handle.RegistrationControl (fun registration =>
    RegistrationInvariant io registration resources.identity pidfdLease)

def ManagedRetired (handle : Handle) (resources : LocalResources) (pidfdLease : Nat) (state : ResourceState) : Prop :=
  LocalRetired handle resources state ∧ RegistrationEpoch.Retired resources.identity pidfdLease state

theorem ManagedRetired.advance (handle : Handle) (resources : LocalResources) (pidfdLease : Nat)
    (before after : ResourceState) (retired : ManagedRetired handle resources pidfdLease before)
    (frame : ResourceAdvance [] before after) : ManagedRetired handle resources pidfdLease after :=
  ⟨retired.1.advance handle resources before after frame,
    retired.2.advance resources.identity pidfdLease before after frame⟩

theorem ManagedControl.finish (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedControl names base io handle resources)
    (root : RootEffects.Observation) (retained : Option Error) (before after : ResourceState) (completion : Completion)
    (execution : handle.Finishes io root retained before completion after) :
    ManagedRetired handle resources control.pidfdLease after := by
  have localRetired := control.toManagedLocalControl.finish names base io handle resources
    root retained before after completion execution
  obtain ⟨_, bodyAfter, runtimeAfter, childAfter, stdout, stderr, child,
    bodyRan, runtimeRan, childRan, _, _, _, _, _, _, _, _, _, drained⟩ :=
    managed_finish_provenance io control.catching handle root retained before after completion execution
  have retired := managed_custody_pumps_retired base io control.runtime control.lifted control.taskFrames control.polling
    handle resources.identity control.pidfdLease control.registration before bodyAfter stdout stderr bodyRan
  have runtimeFrame := managed_runtime_release_frame io control.runtime handle resources.directory control.directory
    bodyAfter runtimeAfter runtimeRan
  have childFrame := managed_child_release_frame names io control.childIO control.childAtomic control.childLocking
    control.childCatching handle resources.pid resources.identity resources.stdin control.children runtimeAfter childAfter child childRan
  have drainFrame := supervisor_drain_frame io control.supervisorMemory control.supervisorFrames handle childAfter after drained
  exact ⟨localRetired, retired.advance resources.identity control.pidfdLease bodyAfter after
    (runtimeFrame.trans [] _ _ _ (childFrame.trans [] _ _ _ drainFrame))⟩

/-- Public await success retires the exact root, group lease, and all owned local resources. -/
theorem await_checked_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedControl names base io handle resources) (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.awaitChecked before (.ok completion) after) :
    ManagedRetired handle resources control.pidfdLease after := by
  obtain ⟨first, last, initial, root, retained, finishBefore, locked, finished, _⟩ :=
    await_checked_root_provenance io control.operationMemory handle before after completion execution
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources control.pidfdLease last after (control.operationFrames.leave _ last after locked.2.1)

theorem try_await_checked_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedControl names base io handle resources) (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.tryAwaitChecked before (.ok (some completion)) after) :
    ManagedRetired handle resources control.pidfdLease after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    try_await_checked_has_locked_execution io control.operationMemory handle before after completion execution
  obtain ⟨root, retained, finishBefore, finished, _, _⟩ :=
    try_await_body_root_provenance io control.operationMemory handle (first, initial) (last, final) completion ran
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources control.pidfdLease last after (control.operationFrames.leave _ last after locked.2.1)

theorem terminate_checked_retirement (names : ResourceNames) (base : MonadSemantics BaseIO ResourceState)
    (io : MonadSemantics IO ResourceState) (handle : Handle) (resources : LocalResources)
    (control : ManagedControl names base io handle resources) (before after : ResourceState) (completion : Completion)
    (execution : io.execute handle.terminateChecked before (.ok completion) after) :
    ManagedRetired handle resources control.pidfdLease after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    terminate_checked_has_locked_execution io control.operationMemory handle before after completion execution
  obtain ⟨root, retained, finishBefore, finished, _⟩ :=
    terminate_body_finish_provenance io control.operationMemory handle (first, initial) (last, final) completion ran
  exact (control.finish names base io handle resources root retained finishBefore last completion finished).advance
    handle resources control.pidfdLease last after (control.operationFrames.leave _ last after locked.2.1)

end Process.CompletionSource
