module

public import Process.GatePrefixSource
import all Process.Managed
import all Process.CompletionSource

public section

namespace Process.LaunchPrefixSource

open Process.Effect Process.Managed ProcessGuard.Posix

private def environment : IO (Except IO.Error (Array (String × String))) := do
  try pure (.ok (← Std.Internal.UV.System.osEnviron))
  catch error => pure (.error error)

private def spawn (arguments : IO.Process.SpawnArgs) : IO (Except IO.Error (IO.Process.Child PipedConfig)) := do
  try pure (.ok (← IO.Process.spawn {arguments with stdin := .piped, stdout := .piped, stderr := .piped}))
  catch error => pure (.error error)

private inductive PreludeOperation : Type → Type where
  | directory (path : String) : PreludeOperation (SysResult Fd)
  | logs (spec : ValidatedSpec) : PreludeOperation (Except Error OpenLogs)
  | readyName : PreludeOperation (Except Error String)
  | environment : PreludeOperation (Except IO.Error (Array (String × String)))
  | supervisor : PreludeOperation (Std.Mutex Model.Managed.State)
  | target : PreludeOperation (Std.Mutex ContainmentEffects.Target)
  | runtime (directory : Fd) (name : String) : PreludeOperation (Std.Mutex (RuntimeDirectoryEffects.CacheState directory name))
  | stdout : PreludeOperation (IO.Ref (Option (PumpEffects.Worker .stdout)))
  | stderr : PreludeOperation (IO.Ref (Option (PumpEffects.Worker .stderr)))
  | custody : PreludeOperation (IO.Ref RetainedLaunchCustody)
  | containment : PreludeOperation (Std.Mutex (Option (Task (Except IO.Error Unit))))
  | child : PreludeOperation (Std.Mutex (Option StdinEffects.ChildState))
  | release : PreludeOperation (Std.Mutex (Option StdinEffects.Release))
  | root : PreludeOperation (Std.Mutex (Option RootEffects.Observation))
  | completion : PreludeOperation (Std.Mutex (Option LaunchCompletion))
  | spawn (arguments : IO.Process.SpawnArgs) : PreludeOperation (Except IO.Error (IO.Process.Child PipedConfig))
  | publishChild (cell : Std.Mutex (Option StdinEffects.ChildState)) (child : IO.Process.Child PipedConfig) : PreludeOperation Unit
  | retain (reference : IO.Ref (Option LaunchCleanupOwner)) (owner : LaunchCleanupOwner) : PreludeOperation Unit
  | close (descriptor : Fd) : PreludeOperation Unit

private def PreludeOperation.invoke : PreludeOperation α → IO α
  | .directory path => openPrivateDirectory path
  | .logs spec => openLogs spec
  | .readyName => freshReadyName
  | .environment => Process.LaunchPrefixSource.environment
  | .supervisor => liftM (Std.Mutex.new Model.Managed.State.prepared)
  | .target => liftM (Std.Mutex.new ContainmentEffects.Target.inactive)
  | .runtime directoryFd name => liftM (Std.Mutex.new (RuntimeDirectoryEffects.CacheState.owned : RuntimeDirectoryEffects.CacheState directoryFd name))
  | .stdout => IO.mkRef none
  | .stderr => IO.mkRef none
  | .custody => IO.mkRef RetainedLaunchCustody.local
  | .containment => liftM (Std.Mutex.new none)
  | .child => liftM (Std.Mutex.new none)
  | .release => liftM (Std.Mutex.new none)
  | .root => liftM (Std.Mutex.new none)
  | .completion => liftM (Std.Mutex.new none)
  | .spawn arguments => Process.LaunchPrefixSource.spawn arguments
  | .publishChild cell spawnedChild => cell.atomically (set (some (StdinEffects.ChildState.piped spawnedChild)))
  | .retain reference owner => reference.set (some owner)
  | .close descriptor => closeIgnoringError descriptor

private def PreludeTrace (io : MonadSemantics IO world) (before after : world) : Prop :=
  ∃ trace, Observes (fun first operation result last =>
    io.execute (PreludeOperation.invoke operation) first result last) before trace after

/-- Native source calls made before the retained owner's worker stage. -/
def PreludePrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (before after : world) : Prop :=
  PreludeTrace io before after ∨
    ∃ (α : Type) (operation : PreludeOperation α) (atCall : world),
      PreludeTrace io before atCall ∧ partialIO.progress (PreludeOperation.invoke operation) atCall after

private theorem PreludeTrace.nil (io : MonadSemantics IO world) (state : world) :
    PreludeTrace io state state := ⟨[], .nil⟩

private theorem PreludeTrace.append (io : MonadSemantics IO world) (before middle after : world)
    (earlier : PreludeTrace io before middle) (operation : PreludeOperation α) (result : α)
    (executed : io.execute (PreludeOperation.invoke operation) middle result after) : PreludeTrace io before after := by
  obtain ⟨trace, observed⟩ := earlier
  exact ⟨trace ++ [⟨_, operation, result⟩], observed.append (.cons executed .nil)⟩

private theorem PreludeTrace.active (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (before middle after : world) (earlier : PreludeTrace io before middle) (operation : PreludeOperation α)
    (progressed : partialIO.progress (PreludeOperation.invoke operation) middle after) : PreludePrefix io partialIO before after :=
  .inr ⟨_, operation, middle, earlier, progressed⟩

private def closeThen (descriptors : List Fd) (result : α) : IO α :=
  match descriptors with
  | [] => pure result
  | descriptor :: rest => do
    closeIgnoringError descriptor
    closeThen rest result

private theorem close_then_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (descriptors : List Fd) (result : α) (before current after : world)
    (earlier : PreludeTrace io before current)
    (progressed : partialIO.progress (closeThen descriptors result) current after) : PreludePrefix io partialIO before after := by
  induction descriptors generalizing current with
  | nil =>
    have same := partialIO.pure_inv progressed
    subst after
    exact .inl earlier
  | cons descriptor rest ih =>
    rcases partialIO.bind_inv progressed with active | ⟨middle, result, closed, continued⟩
    · exact earlier.active io partialIO before current after (.close descriptor) active
    · exact ih _ (earlier.append io before current middle (.close descriptor) result closed) continued

private inductive TailOperation (owner : LaunchCleanupOwner) : Type → Type where
  | uncertain : TailOperation owner Unit
  | contain : TailOperation owner Unit

private def TailOperation.invoke {owner : LaunchCleanupOwner} : TailOperation owner α → IO α
  | .uncertain => markUncertain owner.resources.supervisor
  | .contain => liftM owner.startContainment

private def TailTrace (io : MonadSemantics IO world) (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  ∃ trace, Observes (fun first operation result last =>
    io.execute (TailOperation.invoke (owner := owner) operation) first result last) before trace after

def TailPrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (before after : world) : Prop :=
  TailTrace io owner before after ∨
    ∃ (α : Type) (operation : TailOperation owner α) (atCall : world),
      TailTrace io owner before atCall ∧ partialIO.progress (TailOperation.invoke operation) atCall after

private theorem TailPrefix.same (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (world : world) : TailPrefix io partialIO owner world world := .inl ⟨[], .nil⟩

private theorem TailPrefix.prepend (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (before middle after : world) (operation : TailOperation owner α) (result : α)
    (executed : io.execute (TailOperation.invoke operation) before result middle)
    (rest : TailPrefix io partialIO owner middle after) : TailPrefix io partialIO owner before after := by
  rcases rest with ⟨trace, observed⟩ | ⟨β, active, atCall, ⟨trace, observed⟩, progressed⟩
  · exact .inl ⟨⟨_, operation, result⟩ :: trace, .cons executed observed⟩
  · exact .inr ⟨β, active, atCall, ⟨⟨_, operation, result⟩ :: trace, .cons executed observed⟩, progressed⟩

private theorem tail_return_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (operation : TailOperation owner α) (result : α → β)
    (before after : world)
    (progressed : partialIO.progress (do return result (← TailOperation.invoke operation)) before after) :
    TailPrefix io partialIO owner before after := by
  rcases partialIO.bind_inv progressed with active | ⟨middle, returned, ran, continued⟩
  · exact .inr ⟨_, operation, before, ⟨[], .nil⟩, active⟩
  · have same := partialIO.pure_inv continued
    subst after
    exact .inl ⟨[⟨_, operation, returned⟩], .cons ran .nil⟩

def ReachedWorkers (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (launcher : Launcher) (retained : IO.Ref (Option LaunchCleanupOwner)) (before after : world) : Prop :=
  ∃ (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (spawnedAt storedBefore workersBefore workersAfter : world),
    owner.BeforeSpawn io child before spawnedAt ∧ owner.InitializedCells io child spawnedAt storedBefore ∧
      io.execute (retained.set (some owner)) storedBefore () workersBefore ∧
      owner.ProgressesWithWorkers io partialIO launcher child name workersBefore workersAfter ∧
      TailPrefix io partialIO owner workersAfter after

def CoreProgresses (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (launcher : Launcher) (retained : IO.Ref (Option LaunchCleanupOwner)) (before after : world) : Prop :=
  ∃ spec, partialIO.progress (launchValidatedCore launcher spec retained) before after

private theorem workers_catch_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (launcher : Launcher) (spec : ValidatedSpec) (child : IO.Process.Child PipedConfig)
    (name : String) (owner : LaunchCleanupOwner) (before after : world)
    (progressed : partialIO.progress (try completeWithWorkers launcher spec child name owner
      catch exception => do
        markUncertain owner.resources.supervisor
        pure (.error (.process "complete child-host launch" (toString exception)))) before after) :
    ∃ middle, owner.ProgressesWithWorkers io partialIO launcher child name before middle ∧
      TailPrefix io partialIO owner middle after := by
  rcases catching.catch_inv progressed with active | ⟨failedAt, exception, failed, handled⟩
  · exact ⟨after, ⟨spec, active⟩, .same io partialIO owner after⟩
  · exact ⟨failedAt, ⟨spec, catching.failed failed⟩,
      tail_return_prefix io partialIO owner .uncertain _ failedAt after handled⟩

private theorem TailPrefix.after_trace (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (before middle after : world)
    (earlier : TailTrace io owner before middle) (rest : TailPrefix io partialIO owner middle after) :
    TailPrefix io partialIO owner before after := by
  obtain ⟨first, earlier⟩ := earlier
  rcases rest with ⟨last, observed⟩ | ⟨β, active, atCall, ⟨last, observed⟩, progressed⟩
  · exact .inl ⟨first ++ last, earlier.append observed⟩
  · exact .inr ⟨β, active, atCall, ⟨first ++ last, earlier.append observed⟩, progressed⟩

private theorem workers_catch_returned (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (launcher : Launcher) (spec : ValidatedSpec) (child : IO.Process.Child PipedConfig)
    (name : String) (owner : LaunchCleanupOwner) (before after : world) (result : Except Error Handle)
    (executed : io.execute (try completeWithWorkers launcher spec child name owner
      catch exception => do
        markUncertain owner.resources.supervisor
        pure (.error (.process "complete child-host launch" (toString exception)))) before result after) :
    ∃ middle, owner.ProgressesWithWorkers io partialIO launcher child name before middle ∧
      TailTrace io owner middle after := by
  rcases exceptions.catch_inv executed with executed | ⟨failedAt, exception, failed, handled⟩
  · exact ⟨after, ⟨spec, partialIO.returned executed⟩, [], .nil⟩
  · obtain ⟨returnedAt, result, marked, returned⟩ := io.bind_inv handled
    have same := (io.pure_inv returned).2
    subst after
    exact ⟨failedAt, ⟨spec, catching.failed failed⟩, [⟨_, .uncertain, result⟩], .cons marked .nil⟩

/-- Actual launch-core prefixes retain their source allocation history before entering workers. -/
theorem core_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (returnedCatch : CatchBoundary IO io)
    (launcher : Launcher) (retained : IO.Ref (Option LaunchCleanupOwner)) (before after : world)
    (progressed : CoreProgresses io partialIO launcher retained before after) :
    PreludePrefix io partialIO before after ∨ ReachedWorkers io partialIO launcher retained before after := by
  obtain ⟨spec, progressed⟩ := progressed
  have earlier := PreludeTrace.nil io before
  rcases partialIO.bind_inv progressed with active | ⟨directoryAt, opened, directoryRan, continued⟩
  · exact .inl (earlier.active io partialIO _ _ _ (.directory spec.runtimeDirectory.toString) active)
  · have earlier := earlier.append io _ _ _ (.directory spec.runtimeDirectory.toString) opened directoryRan
    cases opened with
    | error error =>
      have same := partialIO.pure_inv continued
      subst after
      exact .inl (.inl earlier)
    | ok directory =>
      rcases partialIO.bind_inv continued with active | ⟨logsAt, logs, logsRan, continued⟩
      · exact .inl (earlier.active io partialIO _ _ _ (.logs spec) active)
      · have earlier := earlier.append io _ _ _ (.logs spec) logs logsRan
        cases logs with
        | error error => exact .inl (close_then_prefix io partialIO [directory] _ _ _ _ earlier continued)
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
          rcases partialIO.bind_inv continued with active | ⟨namedAt, name, nameRan, continued⟩
          · exact .inl (earlier.active io partialIO _ _ _ .readyName active)
          · have earlier := earlier.append io _ _ _ .readyName name nameRan
            cases name with
            | error error => exact .inl (close_then_prefix io partialIO [logs.stdout, logs.stderr, directory] _ _ _ _ earlier continued)
            | ok name =>
              rcases partialIO.bind_inv continued with active | ⟨environmentAt, inherited, environmentRan, continued⟩
              · exact .inl (earlier.active io partialIO _ _ _ .environment active)
              · have earlier := earlier.append io _ _ _ .environment inherited environmentRan
                cases inherited with
                | error error => exact .inl (close_then_prefix io partialIO [logs.stdout, logs.stderr, directory] _ _ _ _ earlier continued)
                | ok inherited =>
                  let arguments : IO.Process.SpawnArgs := {
                    cmd := spec.childHost.toString
                    args := childHostArguments (spec.runtimeDirectory / name) spec.startupTimeoutMs spec.command
                    cwd := some spec.cwd
                    env := spawnEnvironment (inheritedEnvironmentFrom inherited spec.environmentPolicy ++ spec.environment)
                    inheritEnv := false
                    stdin := .piped, stdout := .piped, stderr := .piped
                  }
                  have environmentNative : io.execute Std.Internal.UV.System.osEnviron namedAt inherited environmentAt := by
                    have action := catch_error_success io returnedCatch _ id namedAt environmentAt inherited environmentRan
                    obtain ⟨nativeAfter, value, native, returned⟩ := io.bind_inv action
                    obtain ⟨same, unchanged⟩ := io.pure_inv returned
                    cases same
                    cases unchanged
                    exact native
                  rcases partialIO.bind_inv continued with active | ⟨supervisorAt, supervisor, allocatedSupervisor, continued⟩
                  · exact .inl (earlier.active io partialIO _ _ _ .supervisor active)
                  · have earlier := earlier.append io _ _ _ .supervisor supervisor allocatedSupervisor
                    rcases partialIO.bind_inv continued with active | ⟨targetAt, target, allocatedTarget, continued⟩
                    · exact .inl (earlier.active io partialIO _ _ _ .target active)
                    · have earlier := earlier.append io _ _ _ .target target allocatedTarget
                      rcases partialIO.bind_inv continued with active | ⟨directoryCellAt, directoryCell, allocatedDirectory, continued⟩
                      · exact .inl (earlier.active io partialIO _ _ _ (.runtime directory name) active)
                      · have earlier := earlier.append io _ _ _ (.runtime directory name) directoryCell allocatedDirectory
                        rcases partialIO.bind_inv continued with active | ⟨stdoutAt, stdout, allocatedStdout, continued⟩
                        · exact .inl (earlier.active io partialIO _ _ _ .stdout active)
                        · have earlier := earlier.append io _ _ _ .stdout stdout allocatedStdout
                          rcases partialIO.bind_inv continued with active | ⟨stderrAt, stderr, allocatedStderr, continued⟩
                          · exact .inl (earlier.active io partialIO _ _ _ .stderr active)
                          · have earlier := earlier.append io _ _ _ .stderr stderr allocatedStderr
                            rcases partialIO.bind_inv continued with active | ⟨custodyAt, custody, allocatedCustody, continued⟩
                            · exact .inl (earlier.active io partialIO _ _ _ .custody active)
                            · have earlier := earlier.append io _ _ _ .custody custody allocatedCustody
                              rcases partialIO.bind_inv continued with active | ⟨containmentAt, containment, allocatedContainment, continued⟩
                              · exact .inl (earlier.active io partialIO _ _ _ .containment active)
                              · have earlier := earlier.append io _ _ _ .containment containment allocatedContainment
                                rcases partialIO.bind_inv continued with active | ⟨childAt, childCell, allocatedChild, continued⟩
                                · exact .inl (earlier.active io partialIO _ _ _ .child active)
                                · have earlier := earlier.append io _ _ _ .child childCell allocatedChild
                                  rcases partialIO.bind_inv continued with active | ⟨releaseAt, release, allocatedRelease, continued⟩
                                  · exact .inl (earlier.active io partialIO _ _ _ .release active)
                                  · have earlier := earlier.append io _ _ _ .release release allocatedRelease
                                    rcases partialIO.bind_inv continued with active | ⟨rootAt, root, allocatedRoot, continued⟩
                                    · exact .inl (earlier.active io partialIO _ _ _ .root active)
                                    · have earlier := earlier.append io _ _ _ .root root allocatedRoot
                                      rcases partialIO.bind_inv continued with active | ⟨spawnBefore, completion, allocatedCompletion, continued⟩
                                      · exact .inl (earlier.active io partialIO _ _ _ .completion active)
                                      · have earlier := earlier.append io _ _ _ .completion completion allocatedCompletion
                                        rcases partialIO.bind_inv continued with active | ⟨spawnAfter, spawned, spawnedRan, continued⟩
                                        · exact .inl (earlier.active io partialIO _ _ _ (.spawn arguments) active)
                                        · have earlier := earlier.append io _ _ _ (.spawn arguments) spawned spawnedRan
                                          cases spawned with
                                          | error error => exact .inl (close_then_prefix io partialIO [logs.stdout, logs.stderr, directory] _ _ _ _ earlier continued)
                                          | ok child =>
                                            rcases partialIO.bind_inv continued with active | ⟨storedBefore, published, publishedChild, continued⟩
                                            · exact .inl (earlier.active io partialIO _ _ _ (.publishChild childCell child) active)
                                            · have earlier := earlier.append io _ _ _ (.publishChild childCell child) published publishedChild
                                              cases published
                                              let sourceOwner : LaunchCleanupOwner := .mk {
                                                rootPid := child.pid, child := childCell, childRelease := release,
                                                rootExitObserved := root, closeStdinHandle := spec.hooks.closeStdinHandle,
                                                target := target, stdoutLog := logs.stdout, stderrLog := logs.stderr,
                                                stdoutPump := stdout, stderrPump := stderr,
                                                runtimeDirectory := {
                                                  descriptor := directory
                                                  readyName := name
                                                  closeDescriptor := spec.hooks.closeRuntimeDirectory
                                                  state := directoryCell
                                                },
                                                custody := custody, supervisor := supervisor, drainTimeoutMs := spec.drainTimeoutMs,
                                                containmentTask := containment, completion := completion
                                              }
                                              rcases partialIO.bind_inv continued with active | ⟨workersBefore, stored, storedRan, continued⟩
                                              · exact .inl (earlier.active io partialIO _ _ _ (.retain retained sourceOwner) active)
                                              · cases stored
                                                have spawnAction := catch_error_success io returnedCatch _ id spawnBefore spawnAfter child spawnedRan
                                                obtain ⟨actualAfter, actualChild, actualSpawn, returned⟩ := io.bind_inv spawnAction
                                                obtain ⟨sameChild, unchanged⟩ := io.pure_inv returned
                                                cases sameChild
                                                cases unchanged
                                                have reached : ∀ (workersAfter : world),
                                                    sourceOwner.ProgressesWithWorkers io partialIO launcher child name workersBefore workersAfter →
                                                      TailPrefix io partialIO sourceOwner workersAfter after →
                                                    ReachedWorkers io partialIO launcher retained before after := by
                                                  intro workersAfter worked tail
                                                  refine ⟨child, sourceOwner, name, spawnAfter, storedBefore, workersBefore, workersAfter, ?_, ?_, storedRan, worked, tail⟩
                                                  · exact ⟨logsAt, namedAt, environmentAt, spawnBefore, inherited,
                                                      {cmd := _, args := _, cwd := _, env := _, inheritEnv := _, setsid := _, stdin := .piped, stdout := .piped, stderr := .piped},
                                                      ⟨_, _, _, directoryAt, stdoutOpenedAt, directoryRan, stdoutOpened, stderrOpened⟩,
                                                      nameRan, environmentNative,
                                                      ⟨supervisorAt, targetAt, directoryCellAt, stdoutAt, stderrAt, custodyAt, containmentAt,
                                                        childAt, releaseAt, rootAt, allocatedSupervisor, allocatedTarget, allocatedDirectory,
                                                        allocatedStdout, allocatedStderr, allocatedCustody, allocatedContainment, allocatedChild,
                                                        allocatedRelease, allocatedRoot, allocatedCompletion⟩, actualSpawn⟩
                                                  · exact ⟨⟨containmentAt, childAt, allocatedChild⟩, publishedChild,
                                                      ⟨childAt, releaseAt, allocatedRelease⟩, ⟨releaseAt, rootAt, allocatedRoot⟩,
                                                      ⟨rootAt, spawnBefore, allocatedCompletion⟩, ⟨targetAt, directoryCellAt, allocatedDirectory⟩,
                                                      ⟨directoryCellAt, stdoutAt, allocatedStdout⟩, ⟨stdoutAt, stderrAt, allocatedStderr⟩,
                                                      ⟨stderrAt, custodyAt, allocatedCustody⟩, ⟨environmentAt, supervisorAt, allocatedSupervisor⟩,
                                                      ⟨supervisorAt, targetAt, allocatedTarget⟩, ⟨custodyAt, containmentAt, allocatedContainment⟩⟩
                                                rcases partialIO.bind_inv continued with active | ⟨completedAt, completed, completedRan, returned⟩
                                                · obtain ⟨middle, worked, tail⟩ := workers_catch_prefix io partialIO exceptions catching launcher spec child name _ workersBefore after active
                                                  exact .inr (reached middle worked tail)
                                                · obtain ⟨middle, worked, tail⟩ := workers_catch_returned io partialIO exceptions catching launcher spec child name _ workersBefore completedAt completed completedRan
                                                  cases completed with
                                                  | ok handle =>
                                                    have same := partialIO.pure_inv returned
                                                    subst after
                                                    exact .inr (reached middle worked (.inl tail))
                                                  | error error =>
                                                    have remaining := tail_return_prefix io partialIO sourceOwner .contain
                                                      (fun _ => Except.error (LaunchError.retained error sourceOwner)) completedAt after returned
                                                    exact .inr (reached middle worked (TailPrefix.after_trace io partialIO sourceOwner middle completedAt after tail remaining))

private def validatePublic (launcher : Launcher) (spec : Spec) : IO (Except LaunchError ValidatedSpec) := do
  try
    match ← validate launcher spec with
    | .error error => pure (.error (.definitive error))
    | .ok validated => pure (.ok validated)
  catch exception => pure (.error (.definitive (.process "prepare child-host launch" (toString exception))))

def BeforeCore (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (launcher : Launcher) (spec : Spec) (before after : world) : Prop :=
  partialIO.progress (validatePublic launcher spec) before after ∨
    (∃ error, io.execute (validatePublic launcher spec) before (.error error) after) ∨
    ∃ validated allocatedBefore,
      io.execute (validatePublic launcher spec) before (.ok validated) allocatedBefore ∧
        partialIO.progress (IO.mkRef (none : Option LaunchCleanupOwner)) allocatedBefore after

private inductive PublicTailOperation : Type → Type where
  | read (reference : IO.Ref (Option LaunchCleanupOwner)) : PublicTailOperation (Option LaunchCleanupOwner)
  | uncertain (owner : LaunchCleanupOwner) : PublicTailOperation Unit
  | contain (owner : LaunchCleanupOwner) : PublicTailOperation Unit

private def PublicTailOperation.invoke : PublicTailOperation α → IO α
  | .read reference => reference.get
  | .uncertain owner => markUncertain owner.resources.supervisor
  | .contain owner => liftM owner.startContainment

private def PublicTailTrace (io : MonadSemantics IO world) (before after : world) : Prop :=
  ∃ trace, Observes (fun first operation result last => io.execute (PublicTailOperation.invoke operation)
    first result last) before trace after

def PublicTailPrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (before after : world) : Prop :=
  PublicTailTrace io before after ∨ ∃ (α : Type) (operation : PublicTailOperation α) (atCall : world),
    PublicTailTrace io before atCall ∧ partialIO.progress (PublicTailOperation.invoke operation) atCall after

private theorem public_tail_handler (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (reference : IO.Ref (Option LaunchCleanupOwner)) (exception : IO.Error) (before after : world)
    (progressed : partialIO.progress (do
      let error := Error.process "complete child-host launch" (toString exception)
      match ← reference.get with
      | none => pure (.error (.definitive error) : Except LaunchError Handle)
      | some owner =>
        markUncertain owner.resources.supervisor
        owner.startContainment
        pure (.error (.retained error owner))) before after) : PublicTailPrefix io partialIO before after := by
  rcases partialIO.bind_inv progressed with active | ⟨readAt, owner, read, continued⟩
  · exact .inr ⟨_, .read reference, before, ⟨[], .nil⟩, active⟩
  · cases owner with
    | none =>
      have same := partialIO.pure_inv continued
      subst after
      exact .inl ⟨[⟨_, .read reference, none⟩], .cons read .nil⟩
    | some owner =>
      rcases partialIO.bind_inv continued with active | ⟨markedAt, marked, mark, continued⟩
      · exact .inr ⟨_, .uncertain owner, readAt, ⟨[⟨_, .read reference, some owner⟩], .cons read .nil⟩, active⟩
      · cases marked
        rcases partialIO.bind_inv continued with active | ⟨containedAt, contained, contain, returned⟩
        · exact .inr ⟨_, .contain owner, markedAt,
            ⟨[⟨_, .read reference, some owner⟩, ⟨_, .uncertain owner, ()⟩], .cons read (.cons mark .nil)⟩, active⟩
        · have same := partialIO.pure_inv returned
          subst after
          exact .inl ⟨[⟨_, .read reference, some owner⟩, ⟨_, .uncertain owner, ()⟩, ⟨_, .contain owner, contained⟩],
            .cons read (.cons mark (.cons contain .nil))⟩

def ReachedCore (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (launcher : Launcher) (spec : Spec) (before after : world) : Prop :=
  ∃ (validated : ValidatedSpec) (allocatedBefore coreBefore coreAfter : world) (reference : IO.Ref (Option LaunchCleanupOwner)),
    io.execute (validatePublic launcher spec) before (.ok validated) allocatedBefore ∧
      io.execute (IO.mkRef (none : Option LaunchCleanupOwner)) allocatedBefore reference coreBefore ∧
      partialIO.progress (launchValidatedCore launcher validated reference) coreBefore coreAfter ∧
      PublicTailPrefix io partialIO coreAfter after

/-- Public launch prefixes expose the actual validated core and its fresh retained-owner cell. -/
theorem launch_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (launcher : Launcher) (spec : Spec) (before after : world)
    (progressed : partialIO.progress (launcher.launch spec) before after) :
    BeforeCore io partialIO launcher spec before after ∨ ReachedCore io partialIO launcher spec before after := by
  rcases partialIO.bind_inv progressed with active | ⟨validatedAt, validated, checked, continued⟩
  · exact .inl (.inl active)
  · cases validated with
    | error error =>
      have same := partialIO.pure_inv continued
      subst after
      exact .inl (.inr (.inl ⟨error, checked⟩))
    | ok validated =>
      rcases partialIO.bind_inv continued with active | ⟨coreBefore, reference, allocated, continued⟩
      · exact .inl (.inr (.inr ⟨validated, validatedAt, checked, active⟩))
      · rcases catching.catch_inv continued with active | ⟨failedAt, exception, failed, handled⟩
        · exact .inr ⟨validated, validatedAt, coreBefore, after, reference, checked, allocated, active,
            .inl ⟨[], .nil⟩⟩
        · exact .inr ⟨validated, validatedAt, coreBefore, failedAt, reference, checked, allocated, catching.failed failed,
            public_tail_handler io partialIO reference exception failedAt after handled⟩

/-- Combining both source layers does not require the launch to return. -/
theorem launch_prefix_core_source (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (returnedCatch : CatchBoundary IO io) (launcher : Launcher) (spec : Spec) (before after : world)
    (progressed : partialIO.progress (launcher.launch spec) before after) :
    BeforeCore io partialIO launcher spec before after ∨
      ∃ allocatedBefore coreBefore coreAfter reference,
        io.execute (IO.mkRef (none : Option LaunchCleanupOwner)) allocatedBefore reference coreBefore ∧
        PublicTailPrefix io partialIO coreAfter after ∧
        (PreludePrefix io partialIO coreBefore coreAfter ∨ ReachedWorkers io partialIO launcher reference coreBefore coreAfter) := by
  rcases launch_prefix io partialIO exceptions catching launcher spec before after progressed with beforeCore | reached
  · exact .inl beforeCore
  · obtain ⟨validated, allocatedBefore, coreBefore, coreAfter, reference, checked, allocated, progressed, tail⟩ := reached
    exact .inr ⟨allocatedBefore, coreBefore, coreAfter, reference, allocated, tail,
      core_prefix io partialIO exceptions catching returnedCatch launcher reference coreBefore coreAfter ⟨validated, progressed⟩⟩

end Process.LaunchPrefixSource
