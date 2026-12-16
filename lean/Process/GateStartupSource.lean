module

public import Process.GatePipeSource
public import Process.InvocationTreeSource
import all Process.Managed
import all Process.SourceEntry

public section

noncomputable section

namespace Process.GateStartupSource

open Process.Effect Process.Managed ProcessGuard ProcessGuard.Posix Process.Guard.Registration

private inductive Operation (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (name : String) : Type → Type where
  | advance (command : Model.Managed.Command) : Operation child owner name (Except Managed.Error Unit)
  | uncertain : Operation child owner name Unit
  | await (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat) :
      Operation child owner name (Except Managed.Error (ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid))
  | gate (registrar : Registrar) (ready : ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid)
      (group : ProcessGroupId) : Operation child owner name
        { result : Except Managed.Error Registration // ∃ trace,
          Executes (GateEffects.program owner.resources.runtimeDirectory.descriptor name child.pid ready group) trace result }
  | allocate : Operation child owner name (Std.Mutex OperationState)

private def invoke (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) :
    Operation child owner name α → IO α
  | .advance command => StateEffects.advance owner.resources.supervisor command
  | .uncertain => markUncertain owner.resources.supervisor
  | .await stdout stderr timeout => StartupEffects.awaitReady child owner.resources.runtimeDirectory.descriptor name
      stdout stderr owner.resources.rootExitObserved timeout
  | .gate registrar ready group => (GateEffects.program owner.resources.runtimeDirectory.descriptor name child.pid ready group).interpret
      (GateEffects.invoke registrar child owner name)
  | .allocate => Std.Mutex.new OperationState.live

private def fail (error : Managed.Error) : Program (Operation child owner name) (Except Managed.Error Handle) :=
  .call .uncertain fun () => .done (.error error)

private def program (launcher : Launcher) (spec : ValidatedSpec) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) :
    Program (Operation child owner name) (Except Managed.Error Handle) :=
  .call (.advance .childSpawned) fun advanced =>
  match advanced with
  | .error error => fail error
  | .ok () => .call (.await stdout stderr spec.startupTimeoutMs) fun awaited =>
    match awaited with
    | .error error => fail error
    | .ok ready => .call (.advance .readyPidMatched) fun matched =>
      match matched with
      | .error error => fail error
      | .ok () =>
        match ProcessGroupId.ofNat? child.pid.toNat with
        | none => .done (.error (.process "register child-host" "spawn returned PID zero"))
        | some group =>
          let registrar : Registrar := {
            client := launcher.client,
            settings := { termTimeout := spec.termTimeout, killTimeout := spec.killTimeout },
            containmentFailure := launcher.containmentFailure }
          .call (.gate registrar ready group) fun checked =>
            match checked.val with
            | .error error => .done (.error error)
            | .ok registration => .call .allocate fun operation =>
              .done (.ok (.mk owner.resources.child owner.resources.childRelease owner.resources.rootExitObserved registration
                owner.resources.stdoutLog owner.resources.stderrLog stdout stderr owner.resources.runtimeDirectory
                owner.resources.closeStdinHandle spec.drainTimeoutMs owner.resources.supervisor operation spec.stdinLock))

private theorem program_is_original (launcher : Launcher) (spec : ValidatedSpec) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) :
    SourceEntry.interpret (invoke child owner name) (program launcher spec child owner name stdout stderr) =
      completePostSpawnLaunch launcher spec child name owner stdout stderr := by
  simp only [program, SourceEntry.interpret, invoke, completePostSpawnLaunch, advanceState, awaitReady]
  congr 1
  funext advanced
  cases advanced with
  | error error => rfl
  | ok value =>
    cases value
    simp only [SourceEntry.interpret, invoke]
    congr 1
    funext awaited
    cases awaited with
    | error error => rfl
    | ok ready =>
      simp only [SourceEntry.interpret, invoke]
      congr 1
      funext matched
      cases matched with
      | error error => rfl
      | ok value =>
        cases value
        dsimp only
        cases group : ProcessGroupId.ofNat? child.pid.toNat with
        | none => rfl
        | some group =>
          simp only [SourceEntry.interpret, invoke]
          congr 1
          funext checked
          cases outcome : checked.val <;> rfl

/-- A path in the original startup invocation reaches this gate's exact child
invocation and its selected protected-write operation. -/
def ParentPath (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GatePipeSource.GateInvocation io child owner name)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat)
    (parent gate write : Nat) (parentBefore : world) (target : Target α) (token : Nat) (calledAt : world) : Prop :=
  ∃ (launcher : Launcher) (spec : ValidatedSpec)
    (ready : ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid)
    (trace : List (Event (Operation child owner name))),
    timeout = spec.startupTimeoutMs ∧ source.directory = owner.resources.runtimeDirectory.descriptor ∧
    HEq ready source.ready ∧
    InvocationTreeSource.Path io tree (invoke child owner name) (program launcher spec child owner name stdout stderr)
      parent parentBefore trace (.gate source.registrar ready source.group) gate source.before ∧
    InvocationTreeSource.Path io tree (GateEffects.invoke source.registrar child owner name)
      (GateEffects.program source.directory name child.pid source.ready source.group)
      gate source.before source.trace (.writeGate source.registration) write source.atCall ∧
    tree.entered parent (completePostSpawnLaunch launcher spec child name owner stdout stderr)
      target token parentBefore calledAt ∧
    tree.entered write (GateEffects.invoke source.registrar child owner name (.writeGate source.registration))
      target token source.atCall calledAt

private def IsGate (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (registrar : Registrar) (ready : ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid)
    (group : ProcessGroupId) : {α : Type} → Operation child owner name α → Prop
  | _, .gate actual accepted selected => actual = registrar ∧ accepted = ready ∧ selected = group
  | _, _ => False

private theorem fail_has_no_gate (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (registrar : Registrar) (ready : ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid)
    (group : ProcessGroupId) (error : Managed.Error) (parent gate : Nat) (before atGate : world)
    (trace : List (Event (Operation child owner name))) (operation : Operation child owner name α)
    (selected : IsGate child owner name registrar ready group operation) :
    ¬ InvocationTreeSource.Path io tree (invoke child owner name) (fail error) parent before trace
      operation gate atGate := by
  intro path
  cases path with
  | here => exact selected
  | step returned rest => cases rest

private theorem gate_path_has_startup (io : MonadSemantics IO world) (tree : InvocationTreeSource.Boundary io Target)
    (launcher : Launcher) (spec : ValidatedSpec) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (registrar : Registrar) (ready : ReadyEffects.Accepted owner.resources.runtimeDirectory.descriptor name child.pid)
    (group : ProcessGroupId) (parent gate : Nat) (before atGate : world)
    (trace : List (Event (Operation child owner name))) (operation : Operation child owner name α)
    (selected : IsGate child owner name registrar ready group operation)
    (path : InvocationTreeSource.Path io tree (invoke child owner name) (program launcher spec child owner name stdout stderr)
      parent before trace operation gate atGate) :
    ∃ awaitBefore awaitAfter,
      tree.returned (tree.left (tree.right parent))
        (StartupEffects.awaitReady child owner.resources.runtimeDirectory.descriptor name stdout stderr
          owner.resources.rootExitObserved spec.startupTimeoutMs) awaitBefore (.ok ready) awaitAfter ∧
      tree.returned (tree.left (tree.right (tree.right parent)))
        (StateEffects.advance owner.resources.supervisor .readyPidMatched) awaitAfter (.ok ()) atGate := by
  cases path with
  | here => exact False.elim selected
  | step spawned rest =>
    rename_i spawnedAt advanced
    cases advanced with
    | error error => exact False.elim (fail_has_no_gate io tree child owner name registrar ready group _ _ _ _ _ _ operation selected rest)
    | ok value =>
      cases value
      cases rest with
      | here => exact False.elim selected
      | step awaited rest =>
        rename_i awaitAfter outcome
        cases outcome with
        | error error => exact False.elim (fail_has_no_gate io tree child owner name registrar ready group _ _ _ _ _ _ operation selected rest)
        | ok accepted =>
          cases rest with
          | here => exact False.elim selected
          | step matched rest =>
            rename_i matchedAt result
            cases result with
            | error error => exact False.elim (fail_has_no_gate io tree child owner name registrar ready group _ _ _ _ _ _ operation selected rest)
            | ok value =>
              cases value
              split at rest
              · cases rest
              · cases rest with
                | here =>
                  obtain ⟨_, rfl, _⟩ := selected
                  exact ⟨_, _, awaited, matched⟩
                | step returned following =>
                  rename_i checked
                  cases result : checked.val with
                  | error error => simp only [result] at following; cases following
                  | ok registration =>
                    simp only [result] at following
                    cases following with
                    | here => exact False.elim selected
                    | step allocated final => cases final

structure ReadyExecution (io : MonadSemantics IO world)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GatePipeSource.GateInvocation io child owner name)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat) where
  before : world
  after : world
  awaited : owner.StartupControl (fun _ roots =>
    io.execute (StartupEffects.awaitReady child source.directory name stdout stderr roots timeout)
      before (.ok source.ready) after)
  matched : owner.SupervisorCell (fun supervisor =>
    io.execute (StateEffects.advance supervisor .readyPidMatched) after (.ok ()) source.before)

theorem parent_path_has_ready_execution (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io Target)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GatePipeSource.GateInvocation io child owner name)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat)
    (parent gate write : Nat) (parentBefore : world) (target : Target α) (token : Nat) (calledAt : world)
    (path : ParentPath io tree child owner name source stdout stderr timeout parent gate write parentBefore target token calledAt) :
    Nonempty (ReadyExecution io child owner name source stdout stderr timeout) := by
  obtain ⟨launcher, spec, ready, trace, rfl, directory, same, earlier, selected, parentEntered, writeEntered⟩ := path
  obtain ⟨before, after, awaited, matched⟩ := gate_path_has_startup io tree launcher spec child owner name stdout stderr
    source.registrar ready source.group parent gate parentBefore source.before trace (.gate source.registrar ready source.group)
    ⟨rfl, rfl, rfl⟩ earlier
  have readyRun := tree.observed awaited
  have converted : io.execute (StartupEffects.awaitReady child source.directory name stdout stderr
      owner.resources.rootExitObserved spec.startupTimeoutMs) before (.ok source.ready) after := by
    have convert : ∀ (actual : Fd) (accepted : ReadyEffects.Accepted actual name child.pid),
        actual = owner.resources.runtimeDirectory.descriptor → HEq ready accepted →
        io.execute (StartupEffects.awaitReady child actual name stdout stderr owner.resources.rootExitObserved spec.startupTimeoutMs)
          before (.ok accepted) after := by
      intro actual accepted directory same
      cases directory
      cases eq_of_heq same
      exact readyRun
    exact convert source.directory source.ready directory same
  exact ⟨⟨before, after, converted, tree.observed matched⟩⟩

noncomputable def ParentPath.execution (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io Target)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GatePipeSource.GateInvocation io child owner name)
    (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr) (timeout : Nat)
    (parent gate write : Nat) (parentBefore : world) (target : Target α) (token : Nat) (calledAt : world)
    (path : ParentPath io tree child owner name source stdout stderr timeout parent gate write parentBefore target token calledAt) :
    ReadyExecution io child owner name source stdout stderr timeout :=
  Classical.choice (parent_path_has_ready_execution io tree child owner name source stdout stderr timeout parent gate write parentBefore
    target token calledAt path)

end Process.GateStartupSource

end
