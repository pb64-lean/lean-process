module

public import Process.CompletionSource
public import Process.Readiness
public import Process.StartupResources
public import Process.CustodyBorrowSource
import all Process.Effect
import all Process.Managed

public section

namespace Process.GatePrefixSource

open Process.Effect Process.Managed ProcessGuard.Posix
open ProcessGuard (ProcessGroupId)

variable {Op : Type → Type} {α : Type}

private theorem executes_invokes (program : Program Op α) (first rest : List (Event Op))
    (operation : Op β) (result : β) (returned : α)
    (followed : Executes program (first ++ ⟨_, operation, result⟩ :: rest) returned) :
    Invokes program first operation := by
  induction first generalizing program with
  | nil => cases followed; exact .here
  | cons event first ih =>
      cases followed with
      | call followed => exact .step (ih _ followed)

private theorem invokes_prefix (program : Program Op α) (first rest : List (Event Op))
    (operation : Op β) (result : β) (active : Op γ)
    (followed : Invokes program (first ++ ⟨_, operation, result⟩ :: rest) active) :
    Invokes program first operation := by
  induction first generalizing program with
  | nil => cases followed; exact .here
  | cons event first ih =>
      cases followed with
      | step followed => exact .step (ih _ followed)

private theorem invokes_where (program : Program Op α) (trace : List (Event Op))
    (operation : Op β) (wanted : ∀ {γ}, Op γ → Prop) (selected : wanted operation)
    (followed : Invokes program trace operation) : InvokesWhere wanted program trace := by
  induction followed with
  | here => exact .here selected
  | step followed ih => exact .step (ih selected)

/-- The native observations at the exact gate call, before that call returns. -/
def Authorized (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (group : ProcessGroupId)
    (before atCall : world) : Prop :=
  group.value = child.pid ∧ ∃ trace,
    GateEffects.AuthorizedPrefix group child.pid trace ∧
      Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last)
        before trace atCall

private theorem gate_observation_authorized (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (registration : Guard.Registration.Registration)
    (before atCall : world) (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall) :
    Authorized io registrar child owner name group before atCall := by
  obtain ⟨identity, _, authorized⟩ := GateEffects.gate_invocation_authorized directory name child.pid ready group trace
    (invokes_where _ trace (.writeGate registration) @GateEffects.Operation.Writes (by trivial) followed)
  exact ⟨identity, trace, authorized, observed⟩

def WritesRegistration (registration : Guard.Registration.Registration) : GateEffects.Operation α → Prop
  | .writeGate actual => actual = registration
  | _ => False

theorem gate_invocation_uses_confirmed_registration
    (directory : Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (registration : Guard.Registration.Registration) (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name pid ready group) trace (.writeGate registration)) :
    group.value = pid ∧ ∃ tentative : Guard.Registration.TentativeRegistration,
      trace = [⟨_, .retainRegistering group, ()⟩, ⟨_, .prepare group, .ok tentative⟩,
        ⟨_, .retainTentative tentative, ()⟩, ⟨_, .getpgid pid, .ok pid⟩,
        ⟨_, .confirm tentative, .ok registration⟩, ⟨_, .retainGuarded registration, ()⟩,
        ⟨_, .advance .registerAcknowledged, .ok ()⟩] := by
  obtain ⟨identity, _, tentative, actual, sameTrace⟩ := GateEffects.gate_invocation_authorized
    directory name pid ready group trace
    (invokes_where _ trace (.writeGate registration) @GateEffects.Operation.Writes (by trivial) followed)
  have sameRegistration : actual = registration := by
    have selected := invokes_where _ trace (.writeGate registration)
      (fun {β} => @WritesRegistration β registration) rfl followed
    rw [sameTrace] at selected
    simp [GateEffects.program, identity] at selected
    cases selected with
    | step selected => cases selected with
      | step selected => cases selected with
        | step selected => cases selected with
          | step selected =>
            simp at selected
            cases selected with
            | step selected => cases selected with
              | step selected => cases selected with
                | step selected => cases selected with
                  | here same => exact same
  subst actual
  exact ⟨identity, tentative, sameTrace⟩

theorem gate_native_registration_calls (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (registration : Guard.Registration.Registration) (before atCall : world)
    (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall) :
    group.value = child.pid ∧
      ∃ (retainedAt preparedAt tentativeAt identifiedAt confirmedAt guardedAt : world)
        (tentative : Guard.Registration.TentativeRegistration),
        GateEffects.Invoked io registrar child owner name (.retainRegistering group) before () retainedAt ∧
        io.execute (registrar.prepare group) retainedAt (.ok tentative) preparedAt ∧
        GateEffects.Invoked io registrar child owner name (.retainTentative tentative) preparedAt () tentativeAt ∧
        io.execute (getpgid child.pid) tentativeAt (.ok child.pid) identifiedAt ∧
        io.execute tentative.confirm identifiedAt (.ok registration) confirmedAt ∧
        GateEffects.Invoked io registrar child owner name (.retainGuarded registration) confirmedAt () guardedAt ∧
        GateEffects.Invoked io registrar child owner name (.advance .registerAcknowledged) guardedAt (.ok ()) atCall := by
  obtain ⟨identity, tentative, rfl⟩ := gate_invocation_uses_confirmed_registration
    directory name child.pid ready group registration trace followed
  cases observed with
  | cons retained rest => cases rest with
    | cons prepared rest => cases rest with
      | cons tentativeRetained rest => cases rest with
        | cons identified rest => cases rest with
          | cons confirmed rest => cases rest with
            | cons guarded rest => cases rest with
              | cons advanced rest =>
                cases rest
                exact ⟨identity, _, _, _, _, _, _, tentative,
                  retained, prepared, tentativeRetained, identified, confirmed, guarded, advanced⟩

theorem gate_has_actual_register_request (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (registration : Guard.Registration.Registration) (before atCall : world)
    (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall) :
    group.value = child.pid ∧ registration.processGroup = group ∧
      registration.ClientProperty (· = registrar.client) ∧
      ∃ (registerAt registeredAt : world) (registered : Σ token, Guard.Client.Client.Registered group token),
        registration.token = registered.1 ∧
        io.execute (registrar.client.registerChecked group) registerAt (.ok registered) registeredAt := by
  obtain ⟨identity, retainedAt, preparedAt, tentativeAt, identifiedAt, confirmedAt, guardedAt,
    tentative, _, prepared, _, _, confirmed, _, _⟩ := gate_native_registration_calls
      io registrar child owner directory name ready group registration before atCall trace followed observed
  obtain ⟨token, groupSame, _, _, client⟩ := RegistrationEpoch.confirmed_resources tentative registration
    (RegistrationEpoch.confirm_preserves_authority io memory tentative registration identifiedAt confirmedAt confirmed)
  obtain ⟨groupOriginal, clientOriginal, custodyAt, releaseAt, confirmationAt, registerAt,
    registered, sameToken, _, _, _, _, requested⟩ := RegistrationEpoch.prepare_allocates_before_register
      io catching throwing registrar group retainedAt preparedAt tentative prepared
  exact ⟨identity, groupSame.trans groupOriginal, (client _).mpr clientOriginal,
    registerAt, preparedAt, registered, token.trans sameToken, requested⟩

def CompletedWritesAuthorized (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (group : ProcessGroupId)
    (before : world) (trace : List (Event GateEffects.Operation)) : Prop :=
  ∀ first rest registration result, trace = first ++ ⟨_, GateEffects.Operation.writeGate registration, result⟩ :: rest →
    ∃ atCall, Authorized io registrar child owner name group before atCall ∧
      Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last) before first atCall

/-- Every completed or currently executing write in an actual finite gate prefix is authorized. -/
theorem gate_prefix_authorized (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGroupId)
    (before after : world)
    (progressed : GateEffects.Progresses io partialIO registrar child owner directory name ready group before after) :
    (∃ trace result, Executes (GateEffects.program directory name child.pid ready group) trace result ∧
      Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last) before trace after ∧
      CompletedWritesAuthorized io registrar child owner name group before trace) ∨
    (∃ (β : Type) (operation : GateEffects.Operation β) (trace : List (Event GateEffects.Operation)) (atCall : world),
      Invokes (GateEffects.program directory name child.pid ready group) trace operation ∧
      Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall ∧
      GateEffects.OperationProgresses io partialIO registrar child owner name operation atCall after ∧
      CompletedWritesAuthorized io registrar child owner name group before trace ∧
      (GateEffects.Operation.Writes operation → Authorized io registrar child owner name group before atCall)) := by
  have observation := Program.interpret_prefix io partialIO (GateEffects.invoke registrar child owner name)
    (GateEffects.program directory name child.pid ready group) before after progressed
  cases observation with
  | completed trace result followed observed =>
      refine .inl ⟨trace, result, followed, observed, ?_⟩
      intro first rest registration result same
      subst trace
      obtain ⟨atCall, earlier, _⟩ := observed.split
      exact ⟨atCall, gate_observation_authorized io registrar child owner directory name ready group registration before atCall first
        (executes_invokes _ first rest (.writeGate registration) result _ followed) earlier, earlier⟩
  | invoking trace operation atCall followed observed progressed =>
      refine .inr ⟨_, operation, trace, atCall, followed, observed, progressed, ?_, ?_⟩
      · intro first rest registration result same
        subst trace
        obtain ⟨writeAt, earlier, _⟩ := observed.split
        exact ⟨writeAt, gate_observation_authorized io registrar child owner directory name ready group registration before writeAt first
          (invokes_prefix _ first rest (.writeGate registration) result _ followed) earlier, earlier⟩
      · intro writing
        cases operation <;> cases writing
        exact gate_observation_authorized io registrar child owner directory name ready group _ before atCall trace followed observed

/-- The native byte write is reached only inside the registration's confirmed-custody lock. -/
theorem write_operation_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (exceptions : ExceptionBoundary IO io)
    (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (prefixMemory : Memory.PrefixBoundary Model.GuardedGroup.State world io memory partialIO)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (registration : Guard.Registration.Registration)
    (before after : world)
    (progressed : GateEffects.OperationProgresses io partialIO registrar child owner name
      (.writeGate registration) before after) :
    GateEffects.DeliveryAction child owner registration fun action =>
      CustodyBorrowSource.Prefix io partialIO memory prefixMemory registration action before after := by
  apply CustodyBorrowSource.with_confirmed_prefix io partialIO memory prefixMemory registration
  rcases catching.catch_inv progressed with writing | ⟨failedAt, error, failed, handled⟩
  · rcases partialIO.bind_inv writing with writing | ⟨writtenAt, result, written, returned⟩
    · exact writing
    · cases result with
      | error error =>
        have unchanged := partialIO.pure_inv returned
        subst after
        exact partialIO.returned written
      | ok value =>
        cases value
        have unchanged := partialIO.pure_inv returned
        subst after
        exact partialIO.returned written
  · have unchanged := partialIO.pure_inv handled
    subst after
    rcases exceptions.bind_inv failed with failed | ⟨writtenAt, result, written, impossible⟩
    · exact catching.failed failed
    · cases result with
      | error error => exact False.elim (exceptions.pure_never impossible)
      | ok value => cases value; exact False.elim (exceptions.pure_never impossible)

theorem authorized_native_sequence (io : MonadSemantics IO world)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (group : ProcessGroupId)
    (before atCall : world) (authorized : Authorized io registrar child owner name group before atCall) :
    group.value = child.pid ∧
      ∃ (retainedAt preparedAt tentativeAt identifiedAt confirmedAt guardedAt : world)
        (tentative : Guard.Registration.TentativeRegistration) (registration : Guard.Registration.Registration),
        GateEffects.Invoked io registrar child owner name (.retainRegistering group) before () retainedAt ∧
        io.execute (registrar.prepare group) retainedAt (.ok tentative) preparedAt ∧
        GateEffects.Invoked io registrar child owner name (.retainTentative tentative) preparedAt () tentativeAt ∧
        io.execute (getpgid child.pid) tentativeAt (.ok child.pid) identifiedAt ∧
        io.execute tentative.confirm identifiedAt (.ok registration) confirmedAt ∧
        GateEffects.Invoked io registrar child owner name (.retainGuarded registration) confirmedAt () guardedAt ∧
        GateEffects.Invoked io registrar child owner name (.advance .registerAcknowledged) guardedAt (.ok ()) atCall := by
  obtain ⟨identity, trace, ⟨tentative, registration, rfl⟩, observed⟩ := authorized
  cases observed with
  | cons retained rest => cases rest with
    | cons prepared rest => cases rest with
      | cons tentativeRetained rest => cases rest with
        | cons identified rest => cases rest with
          | cons confirmed rest => cases rest with
            | cons guarded rest => cases rest with
              | cons advanced rest =>
                cases rest
                exact ⟨identity, _, _, _, _, _, _, tentative, registration,
                  retained, prepared, tentativeRetained, identified, confirmed, guarded, advanced⟩

/-- Authority allocation and confirmation precede the write, independently of its outcome. -/
theorem authorized_initialized_authority (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State world io)
    (release : Memory.Boundary Guard.Registration.Registration.ReleaseCache world io)
    (allocation : Memory.AllocationBoundary Guard.Registration.Registration.ReleaseCache world io release)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (group : ProcessGroupId)
    (before atCall : world) (authorized : Authorized io registrar child owner name group before atCall) :
    group.value = child.pid ∧ ∃ (registration : Guard.Registration.Registration),
      registration.processGroup = group ∧ registration.ClientProperty (· = registrar.client) ∧
      ∃ allocatedFrom allocatedAt, registration.ReleaseCell (fun mutex =>
        release.contents mutex allocatedAt none ∧ ∀ previous, ¬ release.contents mutex allocatedFrom previous) := by
  obtain ⟨identity, retainedAt, preparedAt, tentativeAt, identifiedAt, confirmedAt, guardedAt,
    tentative, registration, retained, prepared, tentativeRetained, identified, confirmed, guarded, advanced⟩ :=
    authorized_native_sequence io registrar child owner name group before atCall authorized
  have same := RegistrationEpoch.confirm_preserves_authority io custody tentative registration identifiedAt confirmedAt confirmed
  obtain ⟨tokenEq, groupEq, custodyEq, releaseEq, clientEq⟩ := RegistrationEpoch.confirmed_resources tentative registration same
  obtain ⟨group, client, _⟩ := RegistrationEpoch.prepare_allocates_before_register io catching throwing
    registrar group retainedAt preparedAt tentative prepared
  obtain ⟨allocatedFrom, allocatedAt, initialized⟩ := RegistrationEpoch.prepare_initializes_release_cache io catching throwing
    release allocation registrar _ retainedAt preparedAt tentative prepared
  exact ⟨identity, registration, groupEq.trans group, (clientEq _).mpr client,
    allocatedFrom, allocatedAt, (releaseEq _).mpr initialized⟩

inductive BeforeGate (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout)
    (stderr : PumpEffects.Worker .stderr) (supervisor : Std.Mutex Model.Managed.State)
    (directory : Fd) (roots : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (before : world) : world → Prop where
  | spawning : partialIO.progress (StateEffects.advance supervisor .childSpawned) before after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | spawnFailed : io.execute (StateEffects.advance supervisor .childSpawned) before (.error error) middle →
      GateEffects.OperationProgresses io partialIO registrar child owner name .markUncertain middle after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | awaiting : io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) start →
      partialIO.progress (StartupEffects.awaitReady child directory name stdout stderr roots timeout) start after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | awaitFailed : io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) start →
      io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout) start (.error error) middle →
      GateEffects.OperationProgresses io partialIO registrar child owner name .markUncertain middle after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | matching (ready : ReadyEffects.Accepted directory name child.pid) :
      io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) start →
      io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout) start (.ok ready) middle →
      partialIO.progress (StateEffects.advance supervisor .readyPidMatched) middle after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | matchFailed (ready : ReadyEffects.Accepted directory name child.pid) :
      io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) start →
      io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout) start (.ok ready) middle →
      io.execute (StateEffects.advance supervisor .readyPidMatched) middle (.error error) failedAt →
      GateEffects.OperationProgresses io partialIO registrar child owner name .markUncertain failedAt after → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after
  | invalidPid (ready : ReadyEffects.Accepted directory name child.pid) :
      io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) start →
      io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout) start (.ok ready) middle →
      io.execute (StateEffects.advance supervisor .readyPidMatched) middle (.ok ()) after →
      ProcessGroupId.ofNat? child.pid.toNat = none → BeforeGate
      io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after

structure EnteredGate (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout)
    (stderr : PumpEffects.Worker .stderr) (supervisor : Std.Mutex Model.Managed.State)
    (directory : Fd) (roots : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (before after : world) where
  startupBefore : world
  startupAfter : world
  gateBefore : world
  gateAfter : world
  ready : ReadyEffects.Accepted directory name child.pid
  group : ProcessGroupId
  spawned : io.execute (StateEffects.advance supervisor .childSpawned) before (.ok ()) startupBefore
  awaited : io.execute (StartupEffects.awaitReady child directory name stdout stderr roots timeout)
    startupBefore (.ok ready) startupAfter
  matched : io.execute (StateEffects.advance supervisor .readyPidMatched) startupAfter (.ok ()) gateBefore
  selected : ProcessGroupId.ofNat? child.pid.toNat = some group
  progressed : GateEffects.Progresses io partialIO registrar child owner directory name ready group gateBefore gateAfter
  continuation : after = gateAfter ∨
    partialIO.progress (liftM (Std.Mutex.new OperationState.live) : IO (Std.Mutex OperationState)) gateAfter after

private theorem bind_pure_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (action : IO α) (result : α → β) (before after : world)
    (progressed : partialIO.progress (do return result (← action)) before after) :
    partialIO.progress action before after := by
  rcases partialIO.bind_inv progressed with active | ⟨middle, value, executed, returned⟩
  · exact active
  · have same := partialIO.pure_inv returned
    subst after
    exact partialIO.returned executed

/-- The real post-spawn function reaches its gate only after its own successful readiness read. -/
theorem post_spawn_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world)
    (progressed : owner.ProgressesPostSpawn io partialIO launcher child name stdout stderr before after) :
    owner.SupervisorCell (fun supervisor => owner.StartupControl (fun directory roots =>
      ∃ timeout registrar, registrar.client = launcher.client ∧
        (BeforeGate io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after ∨
          Nonempty (EnteredGate io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after)))) := by
  obtain ⟨spec, progressed⟩ := progressed
  let registrar : Guard.Registration.Registrar := {
    client := launcher.client
    settings := { termTimeout := spec.termTimeout, killTimeout := spec.killTimeout }
    containmentFailure := launcher.containmentFailure
  }
  refine ⟨spec.startupTimeoutMs, registrar, rfl, ?_⟩
  rcases partialIO.bind_inv progressed with active | ⟨start, spawned, executed, continued⟩
  · exact .inl (.spawning active)
  · cases spawned with
    | error error =>
      exact .inl (.spawnFailed executed (bind_pure_prefix io partialIO _ _ _ _ continued))
    | ok done =>
      cases done
      rcases partialIO.bind_inv continued with active | ⟨readAt, awaited, read, continued⟩
      · exact .inl (.awaiting executed active)
      · cases awaited with
        | error error =>
          exact .inl (.awaitFailed executed read (bind_pure_prefix io partialIO _ _ _ _ continued))
        | ok ready =>
          rcases partialIO.bind_inv continued with active | ⟨gateAt, matched, advanced, continued⟩
          · exact .inl (.matching ready executed read active)
          · cases matched with
            | error error =>
              exact .inl (.matchFailed ready executed read advanced (bind_pure_prefix io partialIO _ _ _ _ continued))
            | ok done =>
              cases done
              dsimp only at continued
              cases selected : ProcessGroupId.ofNat? child.pid.toNat with
              | none =>
                simp only [selected] at continued
                have same := partialIO.pure_inv continued
                subst after
                exact .inl (.invalidPid ready executed read advanced selected)
              | some group =>
                simp only [selected] at continued
                rcases partialIO.bind_inv continued with active | ⟨finishedAt, checked, gated, continued⟩
                · exact .inr ⟨⟨start, readAt, gateAt, after, ready, group, executed, read, advanced, selected, active, .inl rfl⟩⟩
                · refine .inr ⟨⟨start, readAt, gateAt, finishedAt, ready, group, executed, read, advanced, selected,
                    partialIO.returned gated, ?_⟩⟩
                  split at continued
                  · exact .inl (partialIO.pure_inv continued)
                  · rcases partialIO.bind_inv continued with active | ⟨allocatedAt, mutex, allocated, returned⟩
                    · exact .inr active
                    · have same := partialIO.pure_inv returned
                      subst after
                      exact .inr (partialIO.returned allocated)

open Process.Settlement Process.LaunchResources

/-- Authentication is read from the original owned directory during the source startup loop. -/
theorem entered_gate_authenticates_original_directory
    (base : MonadSemantics BaseIO ResourceState) (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (tasks : TaskEffects.Boundary base io)
    (registrar : Guard.Registration.Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (stdout : PumpEffects.Worker .stdout)
    (stderr : PumpEffects.Worker .stderr) (supervisor : Std.Mutex Model.Managed.State)
    (directory : Fd) (roots : Std.Mutex (Option RootEffects.Observation)) (timeout : Nat)
    (before after : ResourceState)
    (entered : EnteredGate io partialIO registrar child owner name stdout stderr supervisor directory roots timeout before after)
    (directoryLease : Nat) (initial : StartupResources.Owned directory directoryLease before)
    (control : StartupResources.Control base io partialIO tasks directory directoryLease stdout stderr)
    (memory : Memory.Boundary Model.Managed.State ResourceState io)
    (frames : StartupResources.LockedFrames io memory [directory])
    (view : Readiness.FileView ResourceState) (files : Readiness.NativeBoundary io view)
    (sameDescriptors : ∀ state descriptor, view.descriptor state descriptor = state.descriptors descriptor) :
    ∃ readAt lease statAt ownerAt payload,
      ResourceAdvance [directory] before readAt ∧
      view.entry readAt directoryLease name = some (view.identity lease) ∧
      (view.metadata statAt lease).identity = view.identity lease ∧
      PrivateInputEffects.Authenticated (view.metadata statAt lease) (view.effectiveOwner ownerAt) (UInt64.ofNat 128) = true ∧
      view.consumed entered.startupAfter lease = payload ∧ parseReadyPayload payload child.pid = .ok () ∧
      view.retired entered.startupAfter lease = true := by
  have frame := StartupResources.advance_state_preserves_owned io memory [directory] frames supervisor
    .childSpawned before entered.startupBefore (.ok ()) entered.spawned
  have owned := initial.advance directory directoryLease before entered.startupBefore frame
  obtain ⟨readAt, lease, statAt, ownerAt, payload, readFrame, named, identity, authenticated, consumed, parsed, retired⟩ :=
    StartupResources.startup_authenticates_original_directory base io partialIO tasks child directory directoryLease
      name stdout stderr roots timeout control view files sameDescriptors entered.startupBefore entered.startupAfter
      entered.ready owned entered.awaited
  exact ⟨readAt, lease, statAt, ownerAt, payload, frame.trans [directory] _ _ _ readFrame,
    named, identity, authenticated, consumed, parsed, retired⟩

/-- A worker-start prefix either remains in its current source action or reaches startup with both published tasks. -/
theorem workers_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (before after : world)
    (progressed : owner.ProgressesWithWorkers io partialIO launcher child name before after) :
    owner.PumpCell .stdout (fun stdoutLog stdoutCell => owner.PumpCell .stderr (fun stderrLog stderrCell =>
      ∃ stdoutSink stdoutEnd stderrSink contain, owner.ContainmentAction (fun action => contain = action) ∧
        (owner.TargetProgresses io partialIO child before after ∨
          ∃ stdoutBefore, owner.ActivatesTarget io child before stdoutBefore ∧
            (partialIO.progress (PumpEffects.startPublished child .stdout stdoutLog stdoutSink stdoutEnd contain stdoutCell)
              stdoutBefore after ∨
              ∃ stdout stderrBefore,
                io.execute (PumpEffects.startPublished child .stdout stdoutLog stdoutSink stdoutEnd contain stdoutCell)
                  stdoutBefore stdout stderrBefore ∧
                (partialIO.progress (PumpEffects.startPublished child .stderr stderrLog stderrSink none contain stderrCell)
                  stderrBefore after ∨
                  ∃ stderr startupBefore,
                    io.execute (PumpEffects.startPublished child .stderr stderrLog stderrSink none contain stderrCell)
                      stderrBefore stderr startupBefore ∧
                    owner.ProgressesPostSpawn io partialIO launcher child name stdout stderr startupBefore after))))) := by
  obtain ⟨spec, progressed⟩ := progressed
  refine ⟨spec.stdoutSink, spec.stdoutEnd, spec.stderrSink, _, rfl, ?_⟩
  rcases partialIO.bind_inv progressed with active | ⟨stdoutBefore, result, targeted, continued⟩
  · exact .inl active
  · cases result
    refine .inr ⟨stdoutBefore, targeted, ?_⟩
    rcases partialIO.bind_inv continued with active | ⟨stderrBefore, stdout, started, continued⟩
    · exact .inl active
    · refine .inr ⟨stdout, stderrBefore, started, ?_⟩
      rcases partialIO.bind_inv continued with active | ⟨startupBefore, stderr, started, continued⟩
      · exact .inl active
      · exact .inr ⟨stderr, startupBefore, started, spec, continued⟩

end Process.GatePrefixSource
