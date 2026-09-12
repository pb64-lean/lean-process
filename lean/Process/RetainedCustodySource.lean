module

public import Process.RetainedControlSource
public import Process.GatePipeSource
import all Process.Managed
import all Process.CompletionSource
import all Process.ChildHostOwnership
import all Process.Guard.Registration

public section

namespace Process.RetainedCustodySource

open Process.Effect Process.Managed Process.CompletionSource Process.Settlement
open Process.Guard.Registration
open ProcessGuard (ProcessGroupId)

def CustodyWrite : GateEffects.Operation α → Prop
  | .retainRegistering _ | .retainTentative _ | .retainGuarded _ | .forgetCustody => True
  | _ => False

private def Before (program : Program GateEffects.Operation α) (bound : Nat) : Prop :=
  ∀ trace {β} (operation : GateEffects.Operation β), Invokes program trace operation →
    CustodyWrite operation → trace.length < bound

private theorem Before.done (value : α) (bound : Nat) : Before (.done value) bound := by
  intro trace β operation invoked
  cases invoked

private theorem Before.call (operation : GateEffects.Operation α)
    (next : α → Program GateEffects.Operation β) (bound : Nat)
    (following : ∀ result, Before (next result) bound) : Before (.call operation next) (bound + 1) := by
  intro trace γ selected invoked write
  cases invoked with
  | here => simp
  | step invoked =>
    have smaller := following _ _ _ invoked write
    simpa only [List.length_cons, Nat.add_lt_add_iff_right] using Nat.add_lt_add_right smaller 1

private theorem Before.no_writes (program : Program GateEffects.Operation α)
    (safe : program.All (fun operation => ¬ CustodyWrite operation)) (bound : Nat) : Before program bound := by
  intro trace β operation invoked write
  have forbidden : ¬ CustodyWrite operation := by
    induction invoked with
    | here => exact safe.1
    | step invoked ih => exact ih (safe.2 _) write
  exact False.elim (forbidden write)

private theorem fail_no_custody_write (error : Managed.Error) :
    (GateEffects.fail error).All (fun operation => ¬ CustodyWrite operation) := by
  simp [GateEffects.fail, Program.All, CustodyWrite]

private theorem after_write_no_custody_write (registration : Registration) (written : Except Managed.Error Unit) :
    (GateEffects.afterWrite registration written).All (fun operation => ¬ CustodyWrite operation) := by
  cases written with
  | error error => exact fail_no_custody_write _
  | ok value =>
    cases value
    refine ⟨by simp [CustodyWrite], ?_⟩
    intro advanced
    cases advanced with
    | error error => exact fail_no_custody_write _
    | ok value =>
      cases value
      refine ⟨by simp [CustodyWrite], ?_⟩
      intro removed
      cases removed with
      | error error => exact fail_no_custody_write _
      | ok value => trivial

private theorem gate_no_custody_write (registration : Registration) :
    (GateEffects.gate registration).All (fun operation => ¬ CustodyWrite operation) := by
  refine ⟨by simp [CustodyWrite], ?_⟩
  intro advanced
  cases advanced with
  | error error => exact fail_no_custody_write _
  | ok value =>
    cases value
    exact ⟨by simp [CustodyWrite], after_write_no_custody_write registration⟩

private theorem abort_before (tentative : TentativeRegistration) : Before (GateEffects.abortInvalid tentative) 2 := by
  apply Before.call
  intro aborted
  cases aborted with
  | error error => exact Before.no_writes _ (fail_no_custody_write _) 1
  | ok value =>
    cases value
    apply Before.call
    intro ignored
    exact Before.done _ _

private theorem confirm_before (tentative : TentativeRegistration) : Before (GateEffects.confirmAndGate tentative) 2 := by
  apply Before.call
  intro confirmed
  cases confirmed with
  | error error => exact Before.no_writes _ (fail_no_custody_write _) 1
  | ok registration =>
    apply Before.call
    intro ignored
    exact Before.no_writes _ (gate_no_custody_write registration) 0

theorem custody_write_index (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (trace : List (Event GateEffects.Operation)) (operation : GateEffects.Operation α)
    (invoked : Invokes (GateEffects.program directory name pid ready group) trace operation)
    (written : CustodyWrite operation) : trace.length < 6 := by
  have bounded : Before (GateEffects.program directory name pid ready group) 6 := by
    unfold GateEffects.program
    split
    · exact Before.done _ _
    · apply Before.call
      intro ignored
      apply Before.call
      intro prepared
      cases prepared with
      | error error =>
        dsimp only
        split
        · apply Before.call
          intro ignored
          exact Before.done _ _
        · exact Before.no_writes _ (fail_no_custody_write _) _
      | ok tentative =>
        apply Before.call
        intro ignored
        apply Before.call
        intro identity
        cases identity with
        | error error => exact abort_before tentative
        | ok actual =>
          dsimp only
          split
          · exact abort_before tentative
          · exact confirm_before tentative
  exact bounded trace operation invoked written

theorem custody_writes_precede_gate (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (writeTrace gateTrace : List (Event GateEffects.Operation)) (operation : GateEffects.Operation α)
    (registration : Registration)
    (written : Invokes (GateEffects.program directory name pid ready group) writeTrace operation)
    (custody : CustodyWrite operation)
    (gated : Invokes (GateEffects.program directory name pid ready group) gateTrace (.writeGate registration)) :
    writeTrace.length < gateTrace.length := by
  have before := custody_write_index directory name pid ready group writeTrace operation written custody
  obtain ⟨_, tentative, rfl⟩ := GatePrefixSource.gate_invocation_uses_confirmed_registration
    directory name pid ready group registration gateTrace gated
  simp only [List.length_cons, List.length_nil]
  omega

private def SavesRegistration : GateEffects.Operation α → Prop
  | .retainTentative _ | .retainGuarded _ => True
  | _ => False

private theorem not_saved_invocation (program : Program GateEffects.Operation α)
    (safe : program.All (fun operation => ¬ SavesRegistration operation))
    (trace : List (Event GateEffects.Operation)) (operation : GateEffects.Operation β)
    (invoked : Invokes program trace operation) (saved : SavesRegistration operation) : False := by
  induction invoked with
  | here => exact safe.1 saved
  | step invoked ih => exact ih (safe.2 _) saved

private theorem no_custody_no_saved (program : Program GateEffects.Operation α)
    (safe : program.All (fun operation => ¬ CustodyWrite operation)) :
    program.All (fun operation => ¬ SavesRegistration operation) := by
  induction program with
  | done => trivial
  | call operation next ih =>
    refine ⟨?_, fun result => ih result (safe.2 result)⟩
    intro saved
    apply safe.1
    cases operation <;> simp_all [SavesRegistration, CustodyWrite]

private theorem abort_no_saved (tentative : TentativeRegistration) :
    (GateEffects.abortInvalid tentative).All (fun operation => ¬ SavesRegistration operation) := by
  refine ⟨by simp [SavesRegistration], ?_⟩
  intro aborted
  cases aborted with
  | error error => exact no_custody_no_saved _ (fail_no_custody_write _)
  | ok value => cases value; exact ⟨by simp [SavesRegistration], fun _ => trivial⟩

private def RetainsGuarded (registration : Registration) : GateEffects.Operation α → Prop
  | .retainGuarded actual => actual = registration
  | _ => False

private def RetainsTentative (registration : TentativeRegistration) : GateEffects.Operation α → Prop
  | .retainTentative actual => actual = registration
  | _ => False

private theorem selected_invocation (wanted : ∀ {α}, GateEffects.Operation α → Prop)
    (program : Program GateEffects.Operation β) (trace : List (Event GateEffects.Operation))
    (operation : GateEffects.Operation α) (selected : wanted operation)
    (invoked : Invokes program trace operation) : InvokesWhere wanted program trace := by
  induction invoked with
  | here => exact .here selected
  | step invoked ih => exact .step (ih selected)

private theorem guarded_not_saved (registration : Registration) (program : Program GateEffects.Operation α)
    (safe : program.All (fun operation => ¬ SavesRegistration operation))
    (trace : List (Event GateEffects.Operation))
    (invoked : InvokesWhere (fun {α} operation => @RetainsGuarded α registration operation) program trace) : False := by
  induction invoked with
  | here selected =>
    apply safe.1
    rename_i β operation next
    cases operation <;> simp_all [RetainsGuarded, SavesRegistration]
  | step invoked ih => exact ih (safe.2 _)

private theorem tentative_not_saved (registration : TentativeRegistration) (program : Program GateEffects.Operation α)
    (safe : program.All (fun operation => ¬ SavesRegistration operation))
    (trace : List (Event GateEffects.Operation))
    (invoked : InvokesWhere (fun {α} operation => @RetainsTentative α registration operation) program trace) : False := by
  induction invoked with
  | here selected =>
    apply safe.1
    rename_i β operation next
    cases operation <;> simp_all [RetainsTentative, SavesRegistration]
  | step invoked ih => exact ih (safe.2 _)

theorem guarded_invocation_prefix (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (registration : Registration) (trace : List (Event GateEffects.Operation))
    (invoked : Invokes (GateEffects.program directory name pid ready group) trace (.retainGuarded registration)) :
    ∃ tentative : TentativeRegistration,
      trace = [⟨_, .retainRegistering group, ()⟩, ⟨_, .prepare group, .ok tentative⟩,
        ⟨_, .retainTentative tentative, ()⟩, ⟨_, .getpgid pid, .ok pid⟩,
        ⟨_, .confirm tentative, .ok registration⟩] := by
  have selected := selected_invocation (fun {α} operation => @RetainsGuarded α registration operation) _ trace (.retainGuarded registration) rfl invoked
  clear invoked
  have invoked := selected
  clear selected
  unfold GateEffects.program at invoked
  split at invoked
  · cases invoked
  · cases invoked with
    | here impossible => cases impossible
    | step invoked => cases invoked with
      | here impossible => cases impossible
      | step invoked =>
        rename_i prepared
        cases prepared with
        | error error =>
          dsimp only at invoked
          split at invoked
          · cases invoked with
            | here impossible => cases impossible
            | step invoked => cases invoked
          · exact False.elim (guarded_not_saved registration _ (no_custody_no_saved _ (fail_no_custody_write _)) _ invoked)
        | ok tentative =>
          cases invoked with
          | here impossible => cases impossible
          | step invoked => cases invoked with
            | here impossible => cases impossible
            | step invoked =>
              rename_i identity
              cases identity with
              | error error => exact False.elim (guarded_not_saved registration _ (abort_no_saved _) _ invoked)
              | ok actual =>
                dsimp only at invoked
                split at invoked
                · exact False.elim (guarded_not_saved registration _ (abort_no_saved _) _ invoked)
                · rename_i same
                  have actualSame : actual = pid := by simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using same
                  subst actual
                  cases invoked with
                  | here impossible => cases impossible
                  | step invoked =>
                    rename_i confirmed
                    cases confirmed with
                    | error error => exact False.elim (guarded_not_saved registration _ (no_custody_no_saved _ (fail_no_custody_write _)) _ invoked)
                    | ok actual =>
                      cases invoked with
                      | here same => cases same; exact ⟨tentative, rfl⟩
                      | step invoked => exact False.elim (guarded_not_saved registration _ (no_custody_no_saved _ (gate_no_custody_write _)) _ invoked)

theorem tentative_invocation_prefix (directory : ProcessGuard.Posix.Fd) (name : String) (pid : UInt32)
    (ready : ReadyEffects.Accepted directory name pid) (group : ProcessGroupId)
    (registration : TentativeRegistration) (trace : List (Event GateEffects.Operation))
    (invoked : Invokes (GateEffects.program directory name pid ready group) trace (.retainTentative registration)) :
    trace = [⟨_, .retainRegistering group, ()⟩, ⟨_, .prepare group, .ok registration⟩] := by
  have selected := selected_invocation (fun {α} operation => @RetainsTentative α registration operation) _ trace (.retainTentative registration) rfl invoked
  clear invoked
  have invoked := selected
  clear selected
  unfold GateEffects.program at invoked
  split at invoked
  · cases invoked
  · cases invoked with
    | here impossible => cases impossible
    | step invoked => cases invoked with
      | here impossible => cases impossible
      | step invoked =>
        rename_i prepared
        cases prepared with
        | error error =>
          dsimp only at invoked
          split at invoked
          · cases invoked with
            | here impossible => cases impossible
            | step invoked => cases invoked
          · exact False.elim (tentative_not_saved registration _ (no_custody_no_saved _ (fail_no_custody_write _)) _ invoked)
        | ok tentative =>
          cases invoked with
          | here same => cases same; rfl
          | step invoked => cases invoked with
            | here impossible => cases impossible
            | step invoked =>
              rename_i identity
              cases identity with
              | error error => exact False.elim (tentative_not_saved registration _ (abort_no_saved _) _ invoked)
              | ok actual =>
                dsimp only at invoked
                split at invoked
                · exact False.elim (tentative_not_saved registration _ (abort_no_saved _) _ invoked)
                · cases invoked with
                  | here impossible => cases impossible
                  | step invoked =>
                    rename_i confirmed
                    cases confirmed with
                    | error error => exact False.elim (tentative_not_saved registration _ (no_custody_no_saved _ (fail_no_custody_write _)) _ invoked)
                    | ok actual => cases invoked with
                      | here impossible => cases impossible
                      | step invoked => exact False.elim (tentative_not_saved registration _ (no_custody_no_saved _ (gate_no_custody_write _)) _ invoked)

inductive Value where
  | local
  | registering (registrar : Registrar) (group : ProcessGroupId)
  | tentative (registration : TentativeRegistration)
  | guarded (registration : Registration)

private def Value.native : Value → RetainedLaunchCustody
  | .local => .local
  | .registering registrar group => .registering registrar group
  | .tentative registration => .tentative registration
  | .guarded registration => .guarded registration

def Value.Reads (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (value : Value) (before after : world) : Prop := io.execute owner.resources.custody.get before value.native after

def Value.Writes (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (value : Value) (before after : world) : Prop := io.execute (owner.resources.custody.set value.native) before () after

def Value.IsPreGate : Value → Prop
  | .local | .tentative _ => True
  | _ => False

def Value.ofOperation (registrar : Registrar) : GateEffects.Operation α → Option Value
  | .retainRegistering group => some (.registering registrar group)
  | .retainTentative registration => some (.tentative registration)
  | .retainGuarded registration => some (.guarded registration)
  | .forgetCustody => some .local
  | _ => none

structure Store (io : MonadSemantics IO world) (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) where
  value : Value
  registrar : Registrar
  directory : ProcessGuard.Posix.Fd
  name : String
  ready : ReadyEffects.Accepted directory name child.pid
  group : ProcessGroupId
  operation : GateEffects.Operation Unit
  trace : List (Event GateEffects.Operation)
  source : Invokes (GateEffects.program directory name child.pid ready group) trace operation
  selected : Value.ofOperation registrar operation = some value
  before : world
  after : world
  sourceBefore : world
  observed : Observes (fun first operation result last =>
    GateEffects.Invoked io registrar child owner name operation first result last) sourceBefore trace before
  written : value.Writes io owner before after

theorem Store.index (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (store : Store io owner child) : store.trace.length < 6 := by
  apply custody_write_index store.directory store.name child.pid store.ready store.group store.trace store.operation store.source
  have selectedWrite : ∀ {α} (operation : GateEffects.Operation α) registrar value,
      Value.ofOperation registrar operation = some value → CustodyWrite operation := by
    intro α operation registrar value selected
    cases operation <;> simp_all [Value.ofOperation, CustodyWrite]
  exact selectedWrite store.operation store.registrar store.value store.selected

theorem Store.guarded_calls (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (store : Store io owner child)
    (registration : Registration) (guarded : store.value = .guarded registration) :
    ∃ (tentative : TentativeRegistration) (prepareBefore prepareAfter confirmBefore : world),
      io.execute (store.registrar.prepare store.group) prepareBefore (.ok tentative) prepareAfter ∧
      io.execute tentative.confirm confirmBefore (.ok registration) store.before := by
  have selectedGuarded : ∀ {α} (operation : GateEffects.Operation α) registrar registration,
      Value.ofOperation registrar operation = some (.guarded registration) → HEq operation (GateEffects.Operation.retainGuarded registration) := by
    intro α operation registrar registration selected
    cases operation <;> simp only [Value.ofOperation, Option.some.injEq] at selected
    all_goals cases selected
    rfl
  have operation := eq_of_heq (selectedGuarded store.operation store.registrar registration (guarded ▸ store.selected))
  have invoked := store.source
  rw [operation] at invoked
  obtain ⟨tentative, trace⟩ := guarded_invocation_prefix store.directory store.name child.pid store.ready store.group registration store.trace invoked
  have observed := store.observed
  rw [trace] at observed
  cases observed with
  | cons retained rest => cases rest with
    | cons prepared rest => cases rest with
      | cons tentativeRetained rest => cases rest with
        | cons identified rest => cases rest with
          | cons confirmed rest =>
            cases rest
            exact ⟨tentative, _, _, _, prepared, confirmed⟩

theorem Store.tentative_call (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (store : Store io owner child)
    (registration : TentativeRegistration) (tentative : store.value = .tentative registration) :
    ∃ before, io.execute (store.registrar.prepare store.group) before (.ok registration) store.before := by
  have selectedTentative : ∀ {α} (operation : GateEffects.Operation α) registrar registration,
      Value.ofOperation registrar operation = some (.tentative registration) → HEq operation (GateEffects.Operation.retainTentative registration) := by
    intro α operation registrar registration selected
    cases operation <;> simp only [Value.ofOperation, Option.some.injEq] at selected
    all_goals cases selected
    rfl
  have operation := eq_of_heq (selectedTentative store.operation store.registrar registration (tentative ▸ store.selected))
  have invoked := store.source
  rw [operation] at invoked
  have trace := tentative_invocation_prefix store.directory store.name child.pid store.ready store.group registration store.trace invoked
  have observed := store.observed
  rw [trace] at observed
  cases observed with
  | cons retained rest => cases rest with
    | cons prepared rest =>
      cases rest
      exact ⟨_, prepared⟩

def LastValue (stores : List (Store io owner child)) : Value :=
  match stores.getLast? with
  | none => .local
  | some store => store.value

def Allocated (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (before after : world) : Prop := io.execute (IO.mkRef RetainedLaunchCustody.local) before owner.resources.custody after

theorem before_spawn_allocates_custody (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : world)
    (birth : owner.BeforeSpawn io child before after) :
    ∃ allocationBefore initialized, Allocated io owner allocationBefore initialized := by
  obtain ⟨createdAt, namedAt, environmentAt, spawnBefore, environment, arguments,
    created, named, environmentRan, allocated, spawned⟩ := birth
  obtain ⟨supervisorAt, targetAt, runtimeAt, stdoutAt, stderrAt, custodyAt, containmentAt, childAt, releaseAt, rootAt,
    supervisor, target, runtime, stdout, stderr, custody, rest⟩ := allocated
  exact ⟨stderrAt, custodyAt, custody⟩

structure SourceScope (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) where
  call : Nat
  sourceCall : Store io owner child → Nat
  covers : world → world → Prop

/-- Native ref observations are the latest committed store from the single
source activation. Source positions increase in the native store journal. -/
structure NativeHistory (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop) where
  scope : SourceScope io owner child
  origins : ∀ allocationBefore initialized current, Allocated io owner allocationBefore initialized →
    scope.covers initialized current → ∀ store : Store io owner child,
      ordered store.after current → scope.sourceCall store = scope.call
  read : ∀ allocationBefore initialized value readBefore readAfter,
    Allocated io owner allocationBefore initialized → scope.covers initialized readBefore →
    value.Reads io owner readBefore readAfter →
    ∃ stores : List (Store io owner child),
      stores.Pairwise (fun first last => first.trace.length < last.trace.length) ∧
      value = LastValue stores ∧
      (∀ store ∈ stores, scope.sourceCall store = scope.call) ∧
      ∀ store : Store io owner child, scope.sourceCall store = scope.call →
        ordered store.after readBefore → store ∈ stores

def ReadScope (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop)
    (native : NativeHistory io owner child ordered) (before : world) : Prop :=
  ∃ allocationBefore initialized, Allocated io owner allocationBefore initialized ∧ native.scope.covers initialized before

theorem guarded_read_allocates_release_cache (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop)
    (native : NativeHistory io owner child ordered) (registration : Registration) (before after : world)
    (read : owner.ReadsGuardedCustody io registration before after)
    (scopeKnown : ReadScope io owner child ordered native before) :
    ∃ allocationBefore initialized, registration.ReleaseCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) allocationBefore mutex initialized) := by
  obtain ⟨allocationBefore, initialized, allocated, covered⟩ := scopeKnown
  obtain ⟨stores, _, value, _⟩ := native.read allocationBefore initialized (.guarded registration) before after allocated covered read
  cases last : stores.getLast? with
  | none => simp only [LastValue, last] at value; cases value
  | some store =>
    have same : store.value = .guarded registration := by simpa only [LastValue, last] using value.symm
    obtain ⟨tentative, prepareBefore, prepareAfter, confirmBefore, prepared, confirmed⟩ :=
      store.guarded_calls io owner child registration same
    obtain ⟨_, _, _, releaseEq, _⟩ := RegistrationEpoch.confirmed_resources tentative registration
      (RegistrationEpoch.confirm_preserves_authority io memory tentative registration confirmBefore store.before confirmed)
    obtain ⟨_, _, custodyAt, releaseAt, _, _, _, _, _, allocatedRelease, _⟩ :=
      RegistrationEpoch.prepare_allocates_before_register io catching throwing store.registrar store.group prepareBefore prepareAfter tentative prepared
    exact ⟨custodyAt, releaseAt, (releaseEq _).mpr allocatedRelease⟩

theorem tentative_read_allocates_abort_cache (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop)
    (native : NativeHistory io owner child ordered) (registration : TentativeRegistration) (before after : world)
    (read : owner.ReadsTentativeCustody io registration before after)
    (scopeKnown : ReadScope io owner child ordered native before) :
    ∃ allocationBefore initialized, registration.AbortCell (fun mutex => io.execute
      (liftM (Std.Mutex.new (none : Option (Σ token, Guard.Client.Client.Acknowledged (.abort token))))) allocationBefore mutex initialized) := by
  obtain ⟨allocationBefore, initialized, allocated, covered⟩ := scopeKnown
  obtain ⟨stores, _, value, _⟩ := native.read allocationBefore initialized (.tentative registration) before after allocated covered read
  cases last : stores.getLast? with
  | none => simp only [LastValue, last] at value; cases value
  | some store =>
    have same : store.value = .tentative registration := by simpa only [LastValue, last] using value.symm
    obtain ⟨prepareBefore, prepared⟩ := store.tentative_call io owner child registration same
    obtain ⟨_, _, _, _, confirmationAt, registerAt, _, _, _, _, _, allocatedAbort, _⟩ :=
      RegistrationEpoch.prepare_allocates_before_register io catching throwing store.registrar store.group prepareBefore store.before registration prepared
    exact ⟨confirmationAt, registerAt, allocatedAbort⟩

theorem guarded_store_is_last (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (stores : List (Store io owner child))
    (ordered : stores.Pairwise (fun first last => first.trace.length < last.trace.length))
    (store : Store io owner child) (member : store ∈ stores) (index : store.trace.length = 5) :
    LastValue stores = store.value := by
  obtain ⟨first, last, rfl⟩ := List.mem_iff_append.mp member
  have tailOrdered := (List.pairwise_append.mp ordered).2.1
  have lastEmpty : last = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro next member
    have later := (List.pairwise_cons.mp tailOrdered).1 next member
    have bound := next.index io owner child
    rw [index] at later
    omega
  subst last
  simp [LastValue]

theorem pre_gate_read_excludes_guarded_store (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop)
    (native : NativeHistory io owner child ordered)
    (value : Value) (readBefore readAfter : world) (read : value.Reads io owner readBefore readAfter)
    (scopeKnown : ReadScope io owner child ordered native readBefore)
    (preGate : value.IsPreGate) (registration : Registration) (store : Store io owner child)
    (guarded : store.value = .guarded registration) (index : store.trace.length = 5)
    (earlier : ordered store.after readBefore) : False := by
  obtain ⟨allocationBefore, initialized, allocated, covered⟩ := scopeKnown
  obtain ⟨stores, inOrder, last, _, present⟩ := native.read allocationBefore initialized value readBefore readAfter allocated covered read
  have sameCall := native.origins allocationBefore initialized readBefore allocated covered store earlier
  have lastGuarded := (guarded_store_is_last io owner child stores inOrder store (present store sameCall earlier) index).trans guarded
  rw [last, lastGuarded] at preGate
  exact preGate

theorem gate_invocation_has_guarded_store (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (name : String)
    (ordered : world → world → Prop) (timeline : GatePipeSource.Timeline io ordered)
    (gate : GatePipeSource.GateInvocation io child owner name) :
    ∃ store : Store io owner child, store.value = .guarded gate.registration ∧ store.trace.length = 5 ∧
      ordered store.after gate.atCall := by
  obtain ⟨identity, tentative, sameTrace⟩ := GatePrefixSource.gate_invocation_uses_confirmed_registration
    gate.directory name child.pid gate.ready gate.group gate.registration gate.trace gate.invoked
  have observed := gate.observed
  rw [sameTrace] at observed
  cases observed with
  | cons retained rest => cases rest with
    | cons prepared rest => cases rest with
      | cons tentativeRetained rest => cases rest with
        | cons identified rest => cases rest with
          | cons confirmed rest => cases rest with
            | cons guarded rest => cases rest with
              | cons advanced rest =>
                cases rest
                let trace : List (Event GateEffects.Operation) := [⟨_, GateEffects.Operation.retainRegistering gate.group, ()⟩,
                  ⟨_, .prepare gate.group, .ok tentative⟩, ⟨_, .retainTentative tentative, ()⟩,
                  ⟨_, .getpgid child.pid, .ok child.pid⟩, ⟨_, .confirm tentative, .ok gate.registration⟩]
                have invoked : Invokes (GateEffects.program gate.directory name child.pid gate.ready gate.group)
                    trace (.retainGuarded gate.registration) := by
                  simp only [GateEffects.program, identity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  apply Invokes.step
                  apply Invokes.step
                  apply Invokes.step
                  apply Invokes.step
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  exact .step .here
                exact ⟨{
                  value := .guarded gate.registration
                  registrar := gate.registrar
                  directory := gate.directory
                  name
                  ready := gate.ready
                  group := gate.group
                  operation := .retainGuarded gate.registration
                  trace
                  source := invoked
                  selected := rfl
                  before := _
                  after := _
                  sourceBefore := gate.before
                  observed := .cons retained (.cons prepared (.cons tentativeRetained (.cons identified (.cons confirmed .nil))))
                  written := guarded
                }, rfl, rfl, timeline.returned advanced⟩

theorem pre_gate_read_excludes_gate (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (child : IO.Process.Child PipedConfig) (name : String) (ordered : world → world → Prop)
    (timeline : GatePipeSource.Timeline io ordered) (native : NativeHistory io owner child ordered)
    (value : Value) (readBefore readAfter : world) (read : value.Reads io owner readBefore readAfter)
    (scopeKnown : ReadScope io owner child ordered native readBefore)
    (preGate : value.IsPreGate) (gate : GatePipeSource.GateInvocation io child owner name)
    (earlier : ordered gate.atCall readBefore) : False := by
  obtain ⟨store, guarded, index, prior⟩ := gate_invocation_has_guarded_store io owner child name ordered timeline gate
  exact pre_gate_read_excludes_guarded_store io owner child ordered native value readBefore readAfter read scopeKnown preGate
    gate.registration store guarded index (timeline.trans prior earlier)

theorem pre_gate_read_has_no_release (parent childIO : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (timeline : GatePipeSource.Timeline parent ordered)
    (pipe : GatePipeSource.NativePipe parent childIO child ordered)
    (writers : GatePipeSource.NativeWriters parent childIO memory holding child owner name ordered pipe)
    (custody : NativeHistory parent owner child ordered)
    (initialized : world) (connected : pipe.connected initialized)
    (value : Value) (readBefore readAfter : world) (read : value.Reads parent owner readBefore readAfter)
    (scopeKnown : ReadScope parent owner child ordered custody readBefore)
    (preGate : value.IsPreGate)
    (lifetime : ∀ before after bytes,
      childIO.execute (ProcessGuard.Posix.Native.readRaw 0 1) before (.ok bytes) after →
        ordered initialized before ∧ ordered before readBefore) : ChildHostOwnership.NoReleaseRead childIO := by
  intro before after bytes executed accepted
  obtain ⟨started, finished⟩ := lifetime before after bytes executed
  obtain ⟨payload, writtenAt, written, earlier⟩ :=
    pipe.read_origin initialized before after bytes connected started executed accepted
  obtain ⟨gate, prior⟩ := (writers.origin payload writtenAt written).has_gate_invocation
    parent memory holding child owner name ordered timeline writtenAt
  exact pre_gate_read_excludes_gate parent owner child name ordered timeline custody value readBefore readAfter read scopeKnown
    preGate gate (timeline.trans prior (timeline.trans earlier finished))

structure NativeHostSpawn (names : ResourceNames) (parent : MonadSemantics IO ResourceState)
    (view : ChildHostOwnership.HostView ResourceState) where
  created : IO.Process.SpawnArgs → ResourceState → IO.Process.Child PipedConfig → ResourceState → ResourceState → Prop
  creation : ∀ (arguments : IO.Process.SpawnArgs) before child after,
    parent.execute (IO.Process.spawn { arguments with stdin := .piped, stdout := .piped, stderr := .piped })
      before child after → ∃ born, created arguments before child born after
  unstarted : ∀ arguments before child born after,
    parent.execute (IO.Process.spawn { arguments with stdin := .piped, stdout := .piped, stderr := .piped }) before child after →
    created arguments before child born after →
    view.Unstarted (names.child child) born

/-- Process-runtime entry and quiescent exit intervals contain no host-code
steps. Their native work cannot execute the workload or create descendants. -/
structure NativeHostRuntime (view : ChildHostOwnership.HostView ResourceState) (identity : Nat) where
  administrative : ResourceState → ResourceState → Prop
  preserves : ∀ before after, administrative before after → view.PreservesUnstarted identity before after

theorem isolated_pre_gate_reaped_group_absent
    (names : ResourceNames) (parent childIO : MonadSemantics IO ResourceState)
    (partialChild : PrefixSemantics IO childIO)
    (view : ChildHostOwnership.HostView ResourceState) (kernel : view.kernel = ResourceState.kernel)
    (spawn : NativeHostSpawn names parent view)
    (memory : Memory.Boundary Model.GuardedGroup.State ResourceState parent)
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : ResourceState → ResourceState → Prop) (timeline : GatePipeSource.Timeline parent ordered)
    (pipe : GatePipeSource.NativePipe parent childIO child ordered)
    (writers : GatePipeSource.NativeWriters parent childIO memory holding child owner name ordered pipe)
    (custody : NativeHistory parent owner child ordered)
    (native : ChildHostOwnership.NativeFrames childIO partialChild (view.PreservesUnstarted (names.child child)))
    (processRuntime : NativeHostRuntime view (names.child child))
    (membership : ChildHostOwnership.NativeGroupMembership view (names.child child))
    (isolation : ChildHostOwnership.GroupIsolation view (names.child child))
    (runtime : Machine.PrefixLoopBoundary childIO partialChild)
    (exceptions : ExceptionBoundary IO childIO)
    (catching : PrefixCatchBoundary IO childIO partialChild exceptions) (loops : Machine.LoopBoundary childIO)
    (arguments : IO.Process.SpawnArgs) (spawnBefore initialized born : ResourceState)
    (spawned : parent.execute (IO.Process.spawn { arguments with stdin := .piped, stdout := .piped, stderr := .piped })
      spawnBefore child initialized)
    (created : spawn.created arguments spawnBefore child born initialized)
    (connected : pipe.connected born)
    (value : Value) (readBefore readAfter final : ResourceState)
    (read : value.Reads parent owner readBefore readAfter) (preGate : value.IsPreGate)
    (scopeKnown : ReadScope parent owner child ordered custody readBefore)
    (lifetime : ∀ before after bytes,
      childIO.execute (ProcessGuard.Posix.Native.readRaw 0 1) before (.ok bytes) after →
        ordered born before ∧ ordered before readBefore)
    (options : ProcessGuard.ChildHostOptions)
    (hostBefore hostAfter : ResourceState)
    (entered : processRuntime.administrative born hostBefore)
    (host : partialChild.progress (ProcessGuard.runChildHost options) hostBefore hostAfter)
    (exited : processRuntime.administrative hostAfter final)
    (reaped : final.kernel.rootReaped (names.child child) = true) :
    final.kernel.groupAlive (names.child child) = false := by
  have blocked := pre_gate_read_has_no_release parent childIO memory holding child owner name ordered timeline pipe
    writers custody born connected value readBefore readAfter read scopeKnown preGate lifetime
  have fresh := processRuntime.preserves born hostBefore entered
    (spawn.unstarted arguments spawnBefore child born initialized spawned created)
  have safe := ChildHostOwnership.host_pre_gate_unstarted childIO partialChild view (names.child child)
    native runtime exceptions catching loops blocked options hostBefore hostAfter fresh host
  have safe := processRuntime.preserves hostAfter final exited safe
  cases alive : final.kernel.groupAlive (names.child child)
  · rfl
  · obtain ⟨member, present⟩ := membership.alive final (by simpa only [kernel] using alive)
    rcases isolation.lineage final member present with same | descendant
    · subst member
      rw [membership.reaped final (by simpa only [kernel] using reaped)] at present
      cases present
    · rw [safe.2 member] at descendant
      cases descendant

inductive ReceiptSource (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (before after : world) : LaunchCustodyReceipt → Prop where
  | unregistered (read : owner.ReadsLocalCustody io before after) :
      ReceiptSource io owner before after .unregistered
  | released (registration : Registration) (readAt terminatedAt : world)
      (receipt : ReleaseEffects.Released registration.token)
      (read : owner.ReadsGuardedCustody io registration before readAt)
      (terminated : owner.TerminatesRegistration io registration readAt (.ok ()) terminatedAt)
      (released : io.execute registration.releaseReceipt terminatedAt (.ok receipt) after) :
      ReceiptSource io owner before after (.released registration.processGroup registration.token
        registration.registration_and_confirmation.1 registration.registration_and_confirmation.2 receipt)
  | aborted (registration : TentativeRegistration) (readAt abortedAt : world)
      (receipt : Guard.Client.Client.Acknowledged (.abort registration.token))
      (read : owner.ReadsTentativeCustody io registration before readAt)
      (aborted : io.execute registration.abort readAt (.ok ()) abortedAt)
      (released : io.execute registration.abortReceipt abortedAt (.ok receipt) after) :
      ReceiptSource io owner before after (.aborted registration.processGroup registration.token
        registration.registration_receipt receipt)

theorem settled_receipt_has_source (io : MonadSemantics IO world) (owner : LaunchCleanupOwner)
    (before after : world) (result : LaunchCustodyReceipt)
    (execution : owner.SettlesCustody io before (.ok result) after) :
    ReceiptSource io owner before after result := by
  obtain ⟨readAt, custody, read, continued⟩ := io.bind_inv execution
  cases custody with
  | «local» =>
    obtain ⟨value, same⟩ := io.pure_inv continued
    cases value
    exact .unregistered (same ▸ read)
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
        obtain ⟨value, same⟩ := io.pure_inv returned
        cases value
        exact .released registration readAt terminatedAt released read stopped (same ▸ release)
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
        obtain ⟨value, same⟩ := io.pure_inv returned
        cases value
        exact .aborted registration readAt abortedAt receipt read abort (same ▸ readReceipt)

theorem settled_resources_have_receipt_source (io : MonadSemantics IO world)
    (owner : LaunchCleanupOwner) (before after : world) (completion : LaunchCompletion)
    (execution : owner.SettlesResources io before (.ok completion) after) :
    ∃ childAt custodyAt pumpsAt runtimeAt child,
      owner.SettlesChild io before (.ok child) childAt ∧
      ReceiptSource io owner childAt custodyAt completion.custody ∧
      owner.SettlesPumps io custodyAt (.ok (completion.stdout, completion.stderr)) pumpsAt ∧
      owner.ReleasesRuntime io pumpsAt (.ok ()) runtimeAt ∧
      owner.InactivatesTarget io runtimeAt after := by
  obtain ⟨childAt, custodyAt, pumpsAt, runtimeAt, child, settled, custody, pumps, runtime, target, _⟩ :=
    settled_resources_provenance io owner before after completion execution
  exact ⟨childAt, custodyAt, pumpsAt, runtimeAt, child, settled,
    settled_receipt_has_source io owner childAt custodyAt completion.custody custody, pumps, runtime, target⟩

end Process.RetainedCustodySource
