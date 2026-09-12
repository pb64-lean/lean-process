module

public import Process.GateDeliverySource
public import Process.ChildHostOwnership
public import Process.SourceEntry
public import Process.LockedBorrowSource
import all Process.Managed
import all Process.GatePrefixSource
import all Process.GateDeliverySource
import all Process.ChildHostOwnership
import all Process.StartupResources

public section

namespace Process.GatePipeSource

open Process.Effect Process.Managed ProcessGuard.Posix
open Process.Guard.Registration

private def Visited (source : Program GateEffects.Operation (Except Managed.Error Registration))
    (trace : List (Event GateEffects.Operation)) : Prop :=
  ∃ first registration result rest,
    trace = first ++ ⟨_, GateEffects.Operation.writeGate registration, result⟩ :: rest ∧
    Invokes source first (.writeGate registration)

private theorem Visited.prepend (operation : GateEffects.Operation α)
    (next : α → Program GateEffects.Operation (Except Managed.Error Registration))
    (value : α) (trace : List (Event GateEffects.Operation))
    (visited : Visited (next value) trace) :
    Visited (.call operation next) (⟨_, operation, value⟩ :: trace) := by
  obtain ⟨first, registration, result, rest, rfl, invoked⟩ := visited
  exact ⟨_ :: first, registration, result, rest, rfl, .step invoked⟩

private theorem fail_not_success (error : Managed.Error) (trace : List (Event GateEffects.Operation))
    (registration : Registration) : ¬ Executes (GateEffects.fail error) trace (.ok registration) := by
  intro followed
  cases followed with
  | call followed => cases followed

private theorem abort_not_success (tentative : TentativeRegistration)
    (trace : List (Event GateEffects.Operation)) (registration : Registration) :
    ¬ Executes (GateEffects.abortInvalid tentative) trace (.ok registration) := by
  intro followed
  cases followed with
  | call followed =>
    rename_i aborted
    cases aborted with
    | error error => exact fail_not_success _ _ _ followed
    | ok value => cases value; cases followed with
      | call followed => cases followed

private theorem gate_success_visited (registration returned : Registration)
    (trace : List (Event GateEffects.Operation))
    (followed : Executes (GateEffects.gate registration) trace (.ok returned)) :
    Visited (GateEffects.gate registration) trace := by
  cases followed with
  | call followed =>
    rename_i advanced
    cases advanced with
    | error error => exact False.elim (fail_not_success _ _ _ followed)
    | ok value =>
      cases value
      cases followed with
      | call followed =>
        exact ⟨[⟨_, .advance .registerAcknowledged, .ok ()⟩], registration, _, _, rfl, .step .here⟩

private theorem confirm_success_visited (tentative : TentativeRegistration) (returned : Registration)
    (trace : List (Event GateEffects.Operation))
    (followed : Executes (GateEffects.confirmAndGate tentative) trace (.ok returned)) :
    Visited (GateEffects.confirmAndGate tentative) trace := by
  cases followed with
  | call followed =>
    rename_i confirmed
    cases confirmed with
    | error error => exact False.elim (fail_not_success _ _ _ followed)
    | ok registration =>
      cases followed with
      | call followed =>
        apply Visited.prepend
        apply Visited.prepend
        exact gate_success_visited registration returned _ followed

private theorem registration_success_visited (directory : Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGuard.ProcessGroupId)
    (returned : Registration) (trace : List (Event GateEffects.Operation))
    (followed : Executes (GateEffects.registrationProgram directory name pid ready group) trace (.ok returned)) :
    Visited (GateEffects.registrationProgram directory name pid ready group) trace := by
  cases followed with
  | call followed =>
    cases followed with
    | call followed =>
      rename_i prepared
      cases prepared with
      | error error =>
        dsimp only at followed
        split at followed
        · cases followed with
          | call followed => cases followed
        · exact False.elim (fail_not_success _ _ _ followed)
      | ok tentative =>
        cases followed with
        | call followed =>
          cases followed with
          | call followed =>
            rename_i identity
            cases identity with
            | error error => exact False.elim (abort_not_success _ _ _ followed)
            | ok actual =>
              dsimp only at followed
              split at followed
              · exact False.elim (abort_not_success _ _ _ followed)
              · rename_i matched
                apply Visited.prepend
                apply Visited.prepend
                apply Visited.prepend
                apply Visited.prepend
                simp only [matched]
                exact confirm_success_visited tentative returned _ followed

theorem completed_gate_has_source_invocation (io : MonadSemantics IO world)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (directory : Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid)
    (group : ProcessGuard.ProcessGroupId) (before after : world) (registration : Registration)
    (executed : GateEffects.Runs io registrar child owner directory name ready group before registration after) :
    ∃ trace atCall actual,
      Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate actual) ∧
      Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall ∧
      ∃ result rest, Observes (fun first operation result last =>
        GateEffects.Invoked io registrar child owner name operation first result last)
        atCall (⟨_, GateEffects.Operation.writeGate actual, result⟩ :: rest) after := by
  obtain ⟨checked, ran, success⟩ := executed
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => GateEffects.Invoked io registrar child owner name operation first result last)
    (GateEffects.invoke registrar child owner name) (fun ran => ran) _ before after checked ran
  rw [success] at followed
  have visited : Visited (GateEffects.program directory name child.pid ready group) trace := by
    unfold GateEffects.program at followed ⊢
    split at followed
    · cases followed
    · rename_i matched
      simp only [matched]
      exact registration_success_visited directory name child.pid ready group registration trace followed
  obtain ⟨first, actual, result, rest, rfl, invoked⟩ := visited
  obtain ⟨atCall, earlier, remaining⟩ := observed.split
  exact ⟨first, atCall, actual, invoked, earlier, result, rest, remaining⟩

structure Timeline (io : MonadSemantics IO world) (ordered : world → world → Prop) : Prop where
  refl : ∀ current, ordered current current
  trans : ∀ {first middle last}, ordered first middle → ordered middle last → ordered first last
  returned : ∀ {α} {action : IO α} {first last value},
    io.execute action first value last → ordered first last

private theorem observations_ordered (io : MonadSemantics IO world)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (invoke : ∀ {α}, Op α → IO α) (before after : world) (trace : List (Event Op))
    (observed : Observes (fun first operation result last => io.execute (invoke operation) first result last)
      before trace after) : ordered before after := by
  induction observed with
  | nil => exact timeline.refl _
  | cons ran rest ih => exact timeline.trans (timeline.returned ran) ih

structure GateInvocation (io : MonadSemantics IO world) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) where
  registrar : Registrar
  directory : Fd
  ready : ReadyEffects.Accepted directory name child.pid
  group : ProcessGuard.ProcessGroupId
  registration : Registration
  before : world
  atCall : world
  trace : List (Event GateEffects.Operation)
  invoked : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration)
  observed : Observes (fun first operation result last =>
    GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall

theorem GateInvocation.authorized (io : MonadSemantics IO world)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (source : GateInvocation io child owner name) :
    GatePrefixSource.Authorized io source.registrar child owner name source.group source.before source.atCall := by
  exact GatePrefixSource.gate_observation_authorized io source.registrar child owner source.directory name
    source.ready source.group source.registration source.before source.atCall source.trace source.invoked source.observed

theorem published_handle_has_gate_invocation (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) (handle : Handle)
    (executed : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    Nonempty (GateInvocation io child owner name) := by
  obtain ⟨startupBefore, startupAfter, gateBefore, gateAfter, timeout, ready, group, registrar,
    registration, advanced, awaited, matched, gated, client, launched⟩ :=
    StartupResources.post_spawn_source_steps io owner launcher child name stdout stderr before after handle executed
  obtain ⟨trace, atCall, actual, invoked, observed, remaining⟩ := completed_gate_has_source_invocation io registrar child owner
    _ name ready group gateBefore gateAfter registration gated
  exact ⟨⟨registrar, _, ready, group, actual, gateBefore, atCall, trace, invoked, observed⟩⟩

theorem published_handle_has_prior_gate (io : MonadSemantics IO world)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) (handle : Handle)
    (executed : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    ∃ source : GateInvocation io child owner name, ordered source.atCall after := by
  obtain ⟨spec, execution⟩ := executed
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
            obtain ⟨trace, atCall, actual, invoked, observed, result, rest, suffix⟩ :=
              completed_gate_has_source_invocation io _ child owner _ name ready _ matchedAt gatedAt
                registration ⟨gated, gateRan, released⟩
            refine ⟨⟨_, _, ready, _, actual, matchedAt, atCall, trace, invoked, observed⟩, ?_⟩
            have earlier := observations_ordered io ordered timeline _ _ _ _ suffix
            exact timeline.trans earlier (timeline.trans (timeline.returned allocated) (timeline.returned returned))
        · cases (io.pure_inv continued).1

structure BorrowedWrite (io : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (writtenAt : world) where
  gate : GateInvocation io child owner name
  borrowedAt : world × Model.GuardedGroup.State
  deliveryAt : world × Model.GuardedGroup.State
  locked : gate.registration.CustodyCell (fun mutex =>
    memory.enter mutex gate.atCall borrowedAt.1 ∧ memory.contents mutex borrowedAt.1 borrowedAt.2 ∧
    holding mutex borrowedAt.1 writtenAt ∧ memory.contents mutex writtenAt borrowedAt.2)
  borrowTrace : List (Event (CustodyBorrowSource.Operation Unit))
  borrowInvocation : Invokes (CustodyBorrowSource.program gate.registration) borrowTrace .action
  borrowObservation : GateEffects.DeliveryAction child owner gate.registration fun action =>
    Observes (fun first operation result last =>
      memory.atomic.execute (CustodyBorrowSource.invoke action operation) first result last)
      borrowedAt borrowTrace deliveryAt
  writeTrace : List (Event GateDeliverySource.Operation)
  writeInvocation : Invokes GateDeliverySource.program writeTrace .write
  writeObservation : Observes (fun first operation result last =>
    io.execute (GateDeliverySource.invoke child owner gate.registration operation) first result last)
    deliveryAt.1 writeTrace writtenAt

theorem delivery_entry_has_source_invocation (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (registration : Registration)
    (native : SourceEntry.Boundary io partialIO GateDeliverySource.Operation
      (GateDeliverySource.invoke child owner registration)) (before writtenAt : world)
    (called : GateEffects.DeliveryAction child owner registration fun action =>
      native.calls action .write before writtenAt) :
    ∃ trace, Invokes GateDeliverySource.program trace .write ∧
      Observes (fun first operation result last =>
        io.execute (GateDeliverySource.invoke child owner registration operation) first result last)
        before trace writtenAt := by
  rcases native.bind_inv called with publishing | ⟨publishedAt, published, publication, continuing⟩
  · have impossible := (native.operation_inv (operation := .publish) publishing).1
    cases impossible
  · cases published
    rcases native.bind_inv continuing with writing | ⟨finishedAt, finished, written, flushing⟩
    · have same := (native.operation_inv (operation := .write) writing).2
      subst writtenAt
      exact ⟨[⟨_, .publish, ()⟩], .step .here, .cons publication .nil⟩
    · cases finished
      have impossible := (native.operation_inv (operation := .flush) flushing).1
      cases impossible

theorem borrowed_write_from_entries (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (gate : GateInvocation io child owner name)
    (native : SourceEntry.Boundary io partialIO GateDeliverySource.Operation
      (GateDeliverySource.invoke child owner gate.registration))
    (locking : LockedBorrowSource.Boundary io memory
      (fun action first last => native.calls action .write first last) holding)
    (writtenAt : world)
    (called : GateEffects.DeliveryAction child owner gate.registration fun action =>
      native.calls (gate.registration.withConfirmedCustody action) .write gate.atCall writtenAt) :
    Nonempty (BorrowedWrite io memory holding child owner name writtenAt) := by
  obtain ⟨acquired, initial, trace, locked, borrowInvocation, borrowObservation, actionCalled⟩ :=
    LockedBorrowSource.with_confirmed_entry_holds_original_cell io memory
      (fun action first last => native.calls action .write first last) holding locking gate.registration
      _ gate.atCall writtenAt called
  obtain ⟨writeTrace, writeInvocation, writeObservation⟩ := delivery_entry_has_source_invocation
    io partialIO child owner gate.registration native acquired writtenAt actionCalled
  exact ⟨⟨gate, (acquired, initial), (acquired, initial), locked, trace, borrowInvocation,
    borrowObservation, writeTrace, writeInvocation, writeObservation⟩⟩

theorem BorrowedWrite.confirmed (io : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (writtenAt : world) (source : BorrowedWrite io memory holding child owner name writtenAt) :
    source.borrowedAt = source.deliveryAt ∧ source.deliveryAt.2.phase = .registered ∧
      source.gate.registration.CustodyCell (fun mutex =>
        memory.enter mutex source.gate.atCall source.borrowedAt.1 ∧
        memory.contents mutex source.borrowedAt.1 source.borrowedAt.2 ∧
        holding mutex source.borrowedAt.1 writtenAt ∧
        memory.contents mutex writtenAt source.borrowedAt.2) ∧
      io.execute (GateDeliverySource.invoke child owner source.gate.registration .publish)
        source.deliveryAt.1 () writtenAt := by
  have borrowed := CustodyBorrowSource.source_action_has_confirmed_state io memory source.gate.registration
    _ source.borrowedAt source.deliveryAt source.borrowTrace source.borrowInvocation source.borrowObservation
  have trace := GateDeliverySource.write_has_published_target source.writeTrace source.writeInvocation
  have observed := source.writeObservation
  rw [trace] at observed
  cases observed with
  | cons published rest =>
    cases rest
    exact ⟨borrowed.1, borrowed.2, source.locked, published⟩

/-- The private gate writer and input through an actually published handle are
the two source owners of the spawned child's stdin handle. -/
inductive WriteSource (io : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) :
    world → Prop where
  | gate {writtenAt} (source : BorrowedWrite io memory holding child owner name writtenAt) :
      ordered source.gate.atCall writtenAt → WriteSource io memory holding child owner name ordered writtenAt
  | input (launcher : Launcher) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
      (before publishedAt writtenAt : world) (handle : Handle) :
      owner.CompletesPostSpawn io launcher child name stdout stderr before handle publishedAt →
      ordered publishedAt writtenAt → WriteSource io memory holding child owner name ordered writtenAt

theorem WriteSource.has_gate_invocation (io : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (writtenAt : world) (source : WriteSource io memory holding child owner name ordered writtenAt) :
    ∃ gate : GateInvocation io child owner name, ordered gate.atCall writtenAt := by
  cases source with
  | gate source earlier => exact ⟨source.gate, earlier⟩
  | input launcher stdout stderr before publishedAt writtenAt handle launched earlier =>
    obtain ⟨gate, gateEarlier⟩ := published_handle_has_prior_gate io ordered timeline owner launcher child name
      stdout stderr before publishedAt handle launched
    exact ⟨gate, timeline.trans gateEarlier earlier⟩

/-- Pipe identity, initially empty pipe storage, and provenance of a consumed
byte from a write activation. A write need not have returned or been flushed. -/
structure NativePipe (parent childIO : MonadSemantics IO world)
    (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop) where
  connected : world → Prop
  writes : IO.FS.Handle → ByteArray → world → Prop
  spawn : ∀ (arguments : IO.Process.SpawnArgs) before after,
    parent.execute (IO.Process.spawn { arguments with stdin := .piped, stdout := .piped, stderr := .piped })
      before child after → connected after
  read_origin : ∀ initialized before after bytes,
    connected initialized → ordered initialized before →
    childIO.execute (Native.readRaw 0 1) before (.ok bytes) after → bytes.data[0]? = some (1 : UInt8) →
    ∃ payload writtenAt, writes child.stdin payload writtenAt ∧ ordered writtenAt before

/-- Call-stack coverage for the private stdin handle. The alternatives contain
source invocations and executions, not gate or custody invariants. -/
structure NativeWriters (parent childIO : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (pipe : NativePipe parent childIO child ordered) : Prop where
  origin : ∀ payload writtenAt, pipe.writes child.stdin payload writtenAt →
    WriteSource parent memory holding child owner name ordered writtenAt

theorem workload_invocation_has_parent_gate (parent childIO : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary childIO)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (timeline : Timeline parent ordered)
    (pipe : NativePipe parent childIO child ordered)
    (writers : NativeWriters parent childIO memory holding child owner name ordered pipe)
    (initialized : world) (connected : pipe.connected initialized)
    (lifetime : ∀ before after bytes, childIO.execute (Native.readRaw 0 1) before (.ok bytes) after →
      ordered initialized before)
    (options : ProcessGuard.ChildHostOptions) (command : ProcessGuard.Command) (before after : world)
    (invoked : ChildHostOwnership.WorkloadInvocation childIO options command before after) :
    command = options.command ∧
      ∃ source : GateInvocation parent child owner name,
        GatePrefixSource.Authorized parent source.registrar child owner name source.group source.before source.atCall ∧
        ∃ readBefore readAfter bytes,
          childIO.execute (Native.readRaw 0 1) readBefore (.ok bytes) readAfter ∧
          bytes.data[0]? = some (1 : UInt8) ∧ ordered source.atCall readBefore := by
  obtain ⟨commandMatches, readBefore, readAfter, bytes, read, accepted⟩ :=
    ChildHostOwnership.workload_invocation_reads_release childIO runtime options command before after invoked
  obtain ⟨payload, writtenAt, written, earlier⟩ := pipe.read_origin initialized readBefore readAfter bytes
    connected (lifetime _ _ _ read) read accepted
  obtain ⟨source, prior⟩ := (writers.origin payload writtenAt written).has_gate_invocation
    parent memory holding child owner name ordered timeline writtenAt
  exact ⟨commandMatches, source, source.authorized parent child owner name,
    readBefore, readAfter, bytes, read, accepted, timeline.trans prior earlier⟩

end Process.GatePipeSource
