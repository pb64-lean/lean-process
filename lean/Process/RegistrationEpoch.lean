module

public import Process.ChannelEpoch
public import Process.Guard.Registration
public import Process.Settlement
public import Process.WireResourceFrames
import all Process.Guard.Registration
import all Process.Model.GuardedGroup

public section

namespace Process.RegistrationEpoch

open Process.Effect Process.Guard.Registration
open ProcessGuard Process.Model.GuardedGroup
open Process.Settlement

/-- All four local cells are allocated before the request that can acquire remote custody. -/
theorem prepare_allocates_before_register (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (registrar : Registrar) (group : ProcessGroupId) (before after : world)
    (tentative : TentativeRegistration)
    (execution : io.execute (registrar.prepare group) before (.ok tentative) after) :
    tentative.processGroup = group ∧ tentative.ClientProperty (· = registrar.client) ∧
      ∃ (custodyAt releaseAt confirmationAt registerAt : world)
        (registered : Σ token, Guard.Client.Client.Registered group token),
        tentative.token = registered.1 ∧
        tentative.CustodyCell (fun mutex => io.execute
          (liftM (Std.Mutex.new State.tentative)) before mutex custodyAt) ∧
        tentative.ReleaseCell (fun mutex => io.execute
          (liftM (Std.Mutex.new (none : Registration.ReleaseCache))) custodyAt mutex releaseAt) ∧
        tentative.ConfirmationCell (fun mutex => io.execute
          (liftM (Std.Mutex.new (none : Option (Σ token, Guard.Client.Client.Acknowledged (.confirm token)))))
          releaseAt mutex confirmationAt) ∧
        tentative.AbortCell (fun mutex => io.execute
          (liftM (Std.Mutex.new (none : Option (Σ token, Guard.Client.Client.Acknowledged (.abort token)))))
          confirmationAt mutex registerAt) ∧
        io.execute (registrar.client.registerChecked group) registerAt (.ok registered) after := by
  obtain ⟨custodyAt, custody, allocatedCustody, continued⟩ := io.bind_inv execution
  obtain ⟨releaseAt, released, allocatedRelease, continued⟩ := io.bind_inv continued
  obtain ⟨confirmationAt, confirmed, allocatedConfirmation, continued⟩ := io.bind_inv continued
  obtain ⟨registerAt, aborted, allocatedAbort, continued⟩ := io.bind_inv continued
  rcases catching.catch_inv continued with ran | ⟨failedAt, error, handled⟩
  · obtain ⟨registeredAt, result, registered, returned⟩ := io.bind_inv ran
    cases result with
    | error failure =>
      dsimp only at returned
      split at returned <;>
        obtain ⟨_, _, _, impossible⟩ := io.bind_inv returned <;>
        cases (io.pure_inv impossible).1
    | ok result =>
      obtain ⟨same, unchanged⟩ := io.pure_inv returned
      cases same
      cases unchanged
      exact ⟨rfl, rfl, custodyAt, releaseAt, confirmationAt, registerAt, result, rfl,
        allocatedCustody, allocatedRelease, allocatedConfirmation, allocatedAbort, registered⟩
  · obtain ⟨closedAt, ignored, closed, thrown⟩ := io.bind_inv handled
    exact False.elim (throwing.throw_inv thrown)

theorem release_success_suffix (token : RegistrationToken) (poll : UInt32) (deadline : Nat)
    (trace : List (Event ReleaseEffects.Operation))
    (execution : (ReleaseEffects.machine token poll deadline).Executes () trace (.ok true)) :
    ∃ (preceding : List (Event ReleaseEffects.Operation))
      (receipt : Guard.Client.Client.CheckedRelease token),
      receipt.value = .ok .released ∧
      trace = preceding ++ [⟨_, .beforeProbe, ()⟩, ⟨_, .mayRelease, true⟩,
        ⟨_, .release token, receipt⟩] := by
  generalize stateEq : () = state at execution
  generalize resultEq : (Except.ok true : Except Error Bool) = result at execution
  induction execution with
  | done execution =>
    cases resultEq
    cases state
    obtain ⟨receipt, released, same⟩ := ReleaseEffects.step_released token poll deadline _ execution
    exact ⟨[], receipt, released, same⟩
  | next execution continued ih =>
    obtain ⟨preceding, receipt, released, same⟩ := ih (by cases ‹Unit›; rfl) resultEq
    exact ⟨_ ++ preceding, receipt, released, by rw [same, List.append_assoc]⟩

theorem prepare_initializes_release_cache (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary Registration.ReleaseCache world io)
    (allocation : Memory.AllocationBoundary Registration.ReleaseCache world io memory)
    (registrar : Registrar) (group : ProcessGroupId) (before after : world)
    (tentative : TentativeRegistration)
    (execution : io.execute (registrar.prepare group) before (.ok tentative) after) :
    ∃ allocatedFrom allocatedAt,
      tentative.ReleaseCell (fun mutex => memory.contents mutex allocatedAt none ∧
        ∀ previous, ¬ memory.contents mutex allocatedFrom previous) := by
  obtain ⟨_, _, custodyAt, releaseAt, _, _, _, _, _, allocated, _, _, _⟩ :=
    prepare_allocates_before_register io catching throwing registrar group before after tentative execution
  exact ⟨custodyAt, releaseAt, allocation.initialized allocated, allocation.fresh allocated⟩

theorem confirm_preserves_authority (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (tentative : TentativeRegistration)
    (registration : Registration) (before after : world)
    (execution : io.execute tentative.confirm before (.ok registration) after) :
    ConfirmsAuthority tentative registration := by
  obtain ⟨finishedAt, result, ran, returned⟩ := io.bind_inv execution
  cases result with
  | error error =>
    dsimp only at returned
    split at returned <;>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv returned <;>
      cases (io.pure_inv impossible).1
  | ok result =>
    obtain ⟨same, unchanged⟩ := io.pure_inv returned
    cases same
    obtain ⟨first, last, initial, final, _, _, _, _, ran⟩ := memory.lock_inv ran
    obtain ⟨readAt, custody, _, continued⟩ := memory.atomic.bind_inv ran
    dsimp only at continued
    split at continued
    · cases (memory.atomic.pure_inv continued).1
    · obtain ⟨cachedAt, cached, _, returned⟩ := memory.atomic.bind_inv continued
      cases cached with
      | none => cases (memory.atomic.pure_inv returned).1
      | some cached =>
        rcases cached with ⟨token, receipt⟩
        dsimp only at returned
        split at returned
        · obtain ⟨same, _⟩ := memory.atomic.pure_inv returned
          cases same
          rfl
        · cases (memory.atomic.pure_inv returned).1
    · obtain ⟨confirmedAt, confirmed, _, continued⟩ := memory.atomic.bind_inv continued
      cases confirmed with
      | error error =>
        obtain ⟨_, _, _, impossible⟩ := memory.atomic.bind_inv continued
        cases (memory.atomic.pure_inv impossible).1
      | ok receipt =>
        obtain ⟨_, _, _, continued⟩ := memory.atomic.bind_inv continued
        obtain ⟨_, _, _, returned⟩ := memory.atomic.bind_inv continued
        obtain ⟨same, _⟩ := memory.atomic.pure_inv returned
        cases same
        rfl

theorem confirmed_resources (tentative : TentativeRegistration) (registration : Registration)
    (same : ConfirmsAuthority tentative registration) :
    registration.token = tentative.token ∧ registration.processGroup = tentative.processGroup ∧
      (∀ property, registration.CustodyCell property ↔ tentative.CustodyCell property) ∧
      (∀ property, registration.ReleaseCell property ↔ tentative.ReleaseCell property) ∧
      (∀ property, registration.ClientProperty property ↔ tentative.ClientProperty property) := by
  unfold ConfirmsAuthority at same
  simp only [Registration.token, TentativeRegistration.token, Registration.processGroup,
    TentativeRegistration.processGroup, Registration.CustodyCell, TentativeRegistration.CustodyCell,
    Registration.ReleaseCell, TentativeRegistration.ReleaseCell, Registration.ClientProperty,
    TentativeRegistration.ClientProperty, same, iff_self, implies_true, and_self]

theorem await_release_io_provenance (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (client : Guard.Client.Client)
    (token : RegistrationToken) (poll : UInt32) (deadline : Nat)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) (before after : world)
    (receipt : ReleaseEffects.Released token)
    (execution : io.execute (ReleaseEffects.awaitChecked client token poll deadline beforeProbe mayRelease)
      before (.ok (some receipt)) after) :
    ∃ (permittedAt releaseAt : world) (checked : Guard.Client.Client.CheckedRelease token),
      io.execute mayRelease permittedAt true releaseAt ∧
      io.execute (client.releaseChecked token) releaseAt checked after ∧
      checked.value = .ok .released := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  split at returned
  · cases (io.pure_inv returned).1
  · cases (io.pure_inv returned).1
  · rename_i succeeded
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
      (fun before operation result after => io.execute
        (ReleaseEffects.invoke client beforeProbe mayRelease operation) before result after)
      (ReleaseEffects.machine token poll deadline)
      (ReleaseEffects.invoke client beforeProbe mayRelease)
      (fun observed => observed) () before after checked ran
    rw [succeeded] at followed
    obtain ⟨preceding, released, success, same⟩ := release_success_suffix token poll deadline trace followed
    rw [same] at observed
    obtain ⟨probeAt, _, observed⟩ := Observes.split observed
    cases observed with
    | cons probed rest =>
      cases rest with
      | cons permitted rest =>
        cases rest with
        | cons releasedAt rest =>
          cases rest
          exact ⟨_, _, released, permitted, releasedAt, success⟩

/-- A returned cached receipt was read under the cache mutex for the exact authority token. -/
theorem retained_release_reads_exact (io : MonadSemantics IO world)
    (memory : Memory.Boundary Registration.ReleaseCache world io)
    (registration : Registration) (before after : world)
    (receipt : ReleaseEffects.Released registration.token)
    (execution : registration.ReadsRelease io before (.ok receipt) after) :
    ∃ first last,
      registration.ReleaseCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧
        memory.contents mutex first (some ⟨registration.token, receipt⟩) ∧
        memory.contents mutex last (some ⟨registration.token, receipt⟩)) := by
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv read
  obtain ⟨sameCache, unchanged⟩ := memory.get_inv ran
  have sameWorld := congrArg Prod.fst unchanged
  have sameCell := congrArg Prod.snd unchanged
  dsimp only at sameCache sameCell
  cases cached with
  | none => cases (io.pure_inv returned).1
  | some cached =>
    rcases cached with ⟨token, stored⟩
    dsimp only at returned
    split at returned
    · rename_i sameToken
      cases sameToken
      obtain ⟨sameReceipt, sameWorld⟩ := io.pure_inv returned
      cases sameReceipt
      cases sameWorld
      exact ⟨first, last, entered, left, by simpa only [Registration.token, ← sameCache] using initialCell,
        by simpa only [Registration.token, sameCell, ← sameCache] using finalCell⟩
    · cases (io.pure_inv returned).1

theorem finish_body_cached_or_fresh (io : MonadSemantics IO world)
    (custody : Memory.Boundary State world io)
    (cache : Memory.Boundary Registration.ReleaseCache world io)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (before after : world × State)
    (execution : registration.ExecutesFinishBody action custody.atomic before (.ok ()) after) :
    (before.2.phase = .closed ∧ after.2 = before.2 ∧
      ∃ receipt, registration.ReadsRelease io before.1 (.ok receipt) after.1) ∨
    (before.2.phase = .registered ∧ after.2 = (acknowledgeRelease before.2).state ∧
      ∃ (actionAfter first last : world) (receipt : ReleaseEffects.Released registration.token),
        io.execute action before.1 (.ok receipt) actionAfter ∧ last = first ∧
        registration.ReleaseCell (fun mutex => cache.enter mutex actionAfter first ∧
          cache.leave mutex last after.1 ∧
          cache.contents mutex last (some ⟨registration.token, receipt⟩))) := by
  obtain ⟨readAt, initial, read, continued⟩ := custody.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := custody.get_inv read
  cases unchanged
  split at continued
  · cases (custody.atomic.pure_inv continued).1
  · rename_i closed
    obtain ⟨releasedAt, result, released, returned⟩ := custody.atomic.bind_inv continued
    obtain ⟨sameCell, released⟩ := custody.lift_inv released
    cases result with
    | error error => cases (custody.atomic.pure_inv returned).1
    | ok receipt =>
      obtain ⟨_, unchanged⟩ := custody.atomic.pure_inv returned
      cases unchanged
      exact .inl ⟨by simpa only [same] using closed, sameCell, receipt, released⟩
  · rename_i registered
    obtain ⟨actionAt, result, ran, continued⟩ := custody.atomic.bind_inv continued
    cases result with
    | error error =>
      obtain ⟨_, _, _, returned⟩ := custody.atomic.bind_inv continued
      cases (custody.atomic.pure_inv returned).1
    | ok receipt =>
      have ran := catch_error_success custody.atomic catching _ _ _ _ _ ran
      obtain ⟨sameCell, ran⟩ := custody.lift_inv ran
      obtain ⟨publishedAt, ignored, published, continued⟩ := custody.atomic.bind_inv continued
      cases ignored
      obtain ⟨publishCell, published⟩ := custody.lift_inv published
      obtain ⟨first, last, initialCache, finalCache, entered, left, _, finalCell, stored⟩ := cache.lock_inv published
      have stored := cache.set_inv stored
      have storedCell := congrArg Prod.snd stored
      dsimp only at storedCell
      obtain ⟨settledAt, ignored, settled, returned⟩ := custody.atomic.bind_inv continued
      cases ignored
      have settled := custody.set_inv settled
      obtain ⟨_, unchanged⟩ := custody.atomic.pure_inv returned
      cases unchanged
      have worldEq := congrArg Prod.fst settled
      have cellEq := congrArg Prod.snd settled
      refine .inr ⟨by simpa only [same] using registered, ?_, actionAt.1, first, last,
        receipt, ran, congrArg Prod.fst stored, entered, ?_, ?_⟩
      · simpa only [same] using cellEq
      · simpa only [worldEq] using left
      · simpa only [storedCell, Registration.token] using finalCell

theorem receipt_body_reads_release (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (registration : Registration)
    (before after : world × State) (receipt : ReleaseEffects.Released registration.token)
    (execution : registration.ExecutesReceiptBody memory.atomic before (.ok receipt) after) :
    before.2.phase = .closed ∧ after.2 = before.2 ∧
      registration.ReadsRelease io before.1 (.ok receipt) after.1 := by
  obtain ⟨readAt, initial, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  cases unchanged
  split at continued
  · rename_i closed
    exact ⟨by simpa only [same] using closed, memory.lift_inv continued⟩
  · cases (memory.atomic.pure_inv continued).1
  · cases (memory.atomic.pure_inv continued).1

theorem release_receipt_has_locked_execution (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (registration : Registration)
    (before after : world) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute registration.releaseReceipt before (.ok receipt) after) :
    ∃ first last initial final,
      registration.CustodyCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      registration.ExecutesReceiptBody memory.atomic (first, initial) (.ok receipt) (last, final) := by
  obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, ran⟩ := memory.lock_inv execution
  exact ⟨first, last, initial, final, ⟨entered, left, initialCell, finalCell⟩, ran⟩

theorem finish_has_locked_execution (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (registration : Registration)
    (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (before after : world)
    (execution : registration.Finishes action io before (.ok ()) after) :
    ∃ first last initial final,
      registration.CustodyCell (fun mutex => memory.enter mutex before first ∧
        memory.leave mutex last after ∧ memory.contents mutex first initial ∧
        memory.contents mutex last final) ∧
      registration.ExecutesFinishBody action memory.atomic (first, initial) (.ok ()) (last, final) := by
  obtain ⟨finishedAt, result, ran, returned⟩ := io.bind_inv execution
  cases result with
  | ok value =>
    cases value
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    obtain ⟨first, last, initial, final, entered, left, initialCell, finalCell, body⟩ := memory.lock_inv ran
    exact ⟨first, last, initial, final, ⟨entered, left, initialCell, finalCell⟩, body⟩
  | error error =>
    cases error <;> dsimp only [Error.requiresContainment] at returned <;>
      obtain ⟨_, _, _, continued⟩ := io.bind_inv returned <;>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued <;>
      cases (io.pure_inv impossible).1

theorem release_receipt_has_closed_custody (io : MonadSemantics IO world)
    (memory : Memory.Boundary State world io) (registration : Registration)
    (before after : world) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute registration.releaseReceipt before (.ok receipt) after) :
    ∃ (last : world) (final : State), final.phase = .closed ∧
      registration.CustodyCell (fun mutex => memory.leave mutex last after ∧
        memory.contents mutex last final) := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    release_receipt_has_locked_execution io memory registration before after receipt execution
  obtain ⟨closed, same, _⟩ := receipt_body_reads_release io memory registration
    (first, initial) (last, final) receipt ran
  have finalEq : final = initial := same
  exact ⟨last, final, by rw [finalEq]; exact closed, locked.2.1, locked.2.2.2⟩

def Retired (identity lease : Nat) (state : ResourceState) : Prop :=
  state.kernel.rootReaped identity = true ∧ state.kernel.groupAlive identity = false ∧
    state.kernel.leaseRetired lease = true

theorem Retired.advance (identity lease : Nat) (before after : ResourceState)
    (retired : Retired identity lease before) (frame : ResourceAdvance [] before after) :
    Retired identity lease after :=
  ⟨frame.kernel.reaped _ retired.1, frame.kernel.absent _ retired.1 retired.2.1,
    frame.kernel.retired _ retired.2.2⟩

def CacheValid (token : RegistrationToken) (identity lease : Nat)
    (state : ResourceState) (cache : Registration.ReleaseCache) : Prop :=
  ∀ stored, cache = some stored → stored.1 = token ∧ Retired identity lease state

theorem CacheValid.empty (token : RegistrationToken) (identity lease : Nat) (state : ResourceState) :
    CacheValid token identity lease state none := by
  intro stored impossible
  cases impossible

theorem CacheValid.publish (token : RegistrationToken) (identity lease : Nat)
    (state : ResourceState) (receipt : ReleaseEffects.Released token)
    (retired : Retired identity lease state) :
    CacheValid token identity lease state (some ⟨token, receipt⟩) := by
  intro stored same
  cases Option.some.inj same
  exact ⟨rfl, retired⟩

theorem CacheValid.advance (token : RegistrationToken) (identity lease : Nat)
    (before after : ResourceState) (cache : Registration.ReleaseCache)
    (valid : CacheValid token identity lease before cache)
    (frame : ResourceAdvance [] before after) : CacheValid token identity lease after cache := by
  intro stored same
  obtain ⟨tokenEq, retired⟩ := valid stored same
  exact ⟨tokenEq, retired.advance identity lease before after frame⟩

theorem retained_release_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Registration.ReleaseCache ResourceState io)
    (frames : CellFrames io memory) (registration : Registration) (before after : ResourceState)
    (receipt : ReleaseEffects.Released registration.token)
    (execution : registration.ReadsRelease io before (.ok receipt) after) :
    ResourceAdvance [] before after := by
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  have frame := cell_get_frame io memory frames registration.authority.releaseEvidence before readAt cached read
  have same : after = readAt := by
    cases cached with
    | none => cases (io.pure_inv returned).1
    | some cached =>
      rcases cached with ⟨token, receipt⟩
      dsimp only at returned
      split at returned
      · exact (io.pure_inv returned).2
      · cases (io.pure_inv returned).1
  exact same ▸ frame

theorem retained_release_refines_retirement (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Registration.ReleaseCache ResourceState io)
    (frames : CellFrames io memory) (registration : Registration) (identity lease : Nat)
    (cache : registration.ReleaseCell (fun mutex => ∀ state stored,
      memory.contents mutex state stored → CacheValid registration.token identity lease state stored))
    (before after : ResourceState) (receipt : ReleaseEffects.Released registration.token)
    (execution : registration.ReadsRelease io before (.ok receipt) after) :
    ResourceAdvance [] before after ∧ Retired identity lease after := by
  obtain ⟨first, last, _, left, _, stored⟩ := retained_release_reads_exact io memory registration
    before after receipt execution
  obtain ⟨_, retired⟩ := cache last _ stored ⟨registration.token, receipt⟩ rfl
  exact ⟨retained_release_frame io memory frames registration before after receipt execution,
    retired.advance identity lease last after (frames.leave _ _ _ left)⟩

theorem release_receipt_frame (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (memory : Memory.Boundary Registration.ReleaseCache ResourceState io)
    (cacheFrames : CellFrames io memory) (registration : Registration)
    (before after : ResourceState) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute registration.releaseReceipt before (.ok receipt) after) :
    ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    release_receipt_has_locked_execution io custody registration before after receipt execution
  obtain ⟨_, _, read⟩ := receipt_body_reads_release io custody registration
    (first, initial) (last, final) receipt ran
  have bodyFrame := retained_release_frame io memory cacheFrames registration first last receipt read
  exact ((custodyFrames.enter _ _ _ locked.1).trans [] _ _ _ bodyFrame).trans [] _ _ _
    (custodyFrames.leave _ _ _ locked.2.1)

theorem release_receipt_refines_retirement (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (memory : Memory.Boundary Registration.ReleaseCache ResourceState io)
    (cacheFrames : CellFrames io memory) (registration : Registration) (identity lease : Nat)
    (cache : registration.ReleaseCell (fun mutex => ∀ state stored,
      memory.contents mutex state stored → CacheValid registration.token identity lease state stored))
    (before after : ResourceState) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute registration.releaseReceipt before (.ok receipt) after) :
    ResourceAdvance [] before after ∧ Retired identity lease after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    release_receipt_has_locked_execution io custody registration before after receipt execution
  obtain ⟨entered, left, _, _⟩ := locked
  obtain ⟨_, _, read⟩ := receipt_body_reads_release io custody registration (first, initial) (last, final) receipt ran
  obtain ⟨readFrame, retired⟩ := retained_release_refines_retirement io memory cacheFrames registration identity lease
    cache first last receipt read
  have entryFrame := custodyFrames.enter _ _ _ entered
  have exitFrame := custodyFrames.leave _ _ _ left
  exact ⟨(entryFrame.trans [] _ _ _ readFrame).trans [] _ _ _ exitFrame,
    retired.advance identity lease last after exitFrame⟩

structure ScheduleFrames (io : MonadSemantics IO ResourceState)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) : Prop where
  probe : ∀ before after, io.execute beforeProbe before () after → ResourceAdvance [] before after
  permitted : ∀ before after result, io.execute mayRelease before result after → ResourceAdvance [] before after
  clock : ∀ before after now, io.execute IO.monoNanosNow before now after → ResourceAdvance [] before after
  sleep : ∀ duration before after, io.execute (IO.sleep duration) before () after → ResourceAdvance [] before after

theorem await_release_frame (io : MonadSemantics IO ResourceState)
    (wire : WireResourceFrames.Control io) (client : Guard.Client.Client)
    (token : RegistrationToken) (poll : UInt32) (deadline : Nat)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) (schedule : ScheduleFrames io beforeProbe mayRelease)
    (before after : ResourceState) (result : Except Error (Option (ReleaseEffects.Released token)))
    (execution : io.execute (ReleaseEffects.awaitChecked client token poll deadline beforeProbe mayRelease)
      before result after) : ResourceAdvance [] before after := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  have unchanged : after = finishedAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  have leaf : ∀ {α} {operation : ReleaseEffects.Operation α} {before after result},
      io.execute (ReleaseEffects.invoke client beforeProbe mayRelease operation) before result after →
      ResourceAdvance [] before after := by
    intro α operation before after result execution
    cases operation with
    | signal token signal => exact wire.signal io client token signal before after result execution
    | release token => exact wire.release_checked io client token before after result execution
    | beforeProbe => cases result; exact schedule.probe before after execution
    | mayRelease => exact schedule.permitted before after result execution
    | clock => exact schedule.clock before after result execution
    | sleep duration => cases result; exact schedule.sleep duration before after execution
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io wire.runtime
    (fun before _ _ after => ResourceAdvance [] before after)
    (ReleaseEffects.machine token poll deadline) (ReleaseEffects.invoke client beforeProbe mayRelease)
    leaf () before after checked ran
  exact WireResourceFrames.observations_frame before after trace observed

theorem finish_body_frame (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary State ResourceState io)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState io) (frames : CellFrames io cache)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (actionFrame : ∀ before after receipt, io.execute action before (.ok receipt) after → ResourceAdvance [] before after)
    (before after : ResourceState × State)
    (execution : registration.ExecutesFinishBody action custody.atomic before (.ok ()) after) :
    ResourceAdvance [] before.1 after.1 := by
  rcases finish_body_cached_or_fresh io custody cache catching registration action before after execution with
    ⟨_, _, receipt, read⟩ | ⟨_, _, actionAfter, first, last, receipt, ran, sameWorld, entered, left, _⟩
  · exact retained_release_frame io cache frames registration before.1 after.1 receipt read
  · cases sameWorld
    exact ((actionFrame _ _ _ ran).trans [] _ _ _ (frames.enter _ _ _ entered)).trans [] _ _ _
      (frames.leave _ _ _ left)

theorem finish_frame (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState io) (cacheFrames : CellFrames io cache)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (actionFrame : ∀ before after receipt, io.execute action before (.ok receipt) after → ResourceAdvance [] before after)
    (before after : ResourceState) (execution : registration.Finishes action io before (.ok ()) after) :
    ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    finish_has_locked_execution io custody registration action before after execution
  have bodyFrame := finish_body_frame io custody cache cacheFrames catching registration action actionFrame
    (first, initial) (last, final) ran
  exact ((custodyFrames.enter _ _ _ locked.1).trans [] _ _ _ bodyFrame).trans [] _ _ _
    (custodyFrames.leave _ _ _ locked.2.1)

private theorem await_released_frame (io : MonadSemantics IO ResourceState)
    (wire : WireResourceFrames.Control io) (registration : Registration)
    (timeout : Timeout) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (schedule : ScheduleFrames io beforeProbe mayRelease)
    (before after : ResourceState)
    (result : Except Error (Option (ReleaseEffects.Released registration.token)))
    (execution : io.execute (registration.awaitReleased timeout beforeProbe mayRelease) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨startedAt, start, timed, awaited⟩ := io.bind_inv execution
  exact (schedule.clock before startedAt start timed).trans [] _ _ _
    (await_release_frame io wire registration.authority.client registration.token
      (UInt32.ofNat registration.authority.settings.pollInterval.milliseconds)
      (start + timeout.milliseconds * 1_000_000) beforeProbe mayRelease schedule startedAt after result awaited)

private theorem registration_signal_frame (io : MonadSemantics IO ResourceState)
    (wire : WireResourceFrames.Control io) (registration : Registration) (signal : ManagedSignal)
    (before after : ResourceState) (result : Except Error Unit)
    (execution : io.execute (registration.signal signal) before result after) : ResourceAdvance [] before after := by
  obtain ⟨signaledAt, checked, ran, returned⟩ := io.bind_inv execution
  have unchanged : after = signaledAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  exact wire.signal io registration.authority.client registration.token signal before after checked ran

def ReleaseInvocation (io : MonadSemantics IO world) (registration : Registration)
    (mayRelease : IO Bool) (after : world) : Prop :=
  ∃ (permittedAt releasedAt : world) (checked : Guard.Client.Client.CheckedRelease registration.token),
    io.execute mayRelease permittedAt true releasedAt ∧ checked.value = .ok .released ∧
    registration.ClientProperty (fun client => io.execute (client.releaseChecked registration.token)
      releasedAt checked after)

private theorem await_released_provenance (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (registration : Registration)
    (timeout : Timeout) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (before after : world) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute (registration.awaitReleased timeout beforeProbe mayRelease)
      before (.ok (some receipt)) after) : ReleaseInvocation io registration mayRelease after := by
  obtain ⟨startedAt, start, _, awaited⟩ := io.bind_inv execution
  obtain ⟨permittedAt, releasedAt, checked, permitted, released, success⟩ :=
    await_release_io_provenance io runtime registration.authority.client registration.token
      (UInt32.ofNat registration.authority.settings.pollInterval.milliseconds)
      (start + timeout.milliseconds * 1_000_000) beforeProbe mayRelease startedAt after receipt awaited
  exact ⟨permittedAt, releasedAt, checked, permitted, success, released⟩

private theorem terminate_registered_provenance (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (registration : Registration)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) (before after : world)
    (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute (registration.terminateRegistered beforeProbe mayRelease)
      before (.ok receipt) after) : ReleaseInvocation io registration mayRelease after := by
  obtain ⟨signaledAt, signaled, _, continued⟩ := io.bind_inv execution
  cases signaled with
  | error error => cases (io.pure_inv continued).1
  | ok value =>
    cases value
    obtain ⟨awaitedAt, result, awaited, continued⟩ := io.bind_inv continued
    cases result with
    | error error => cases (io.pure_inv continued).1
    | ok result =>
      cases result with
      | some receipt =>
        obtain ⟨_, unchanged⟩ := io.pure_inv continued
        cases unchanged
        exact await_released_provenance io runtime registration registration.authority.settings.termTimeout
          beforeProbe mayRelease signaledAt after receipt awaited
      | none =>
        obtain ⟨killedAt, killed, _, continued⟩ := io.bind_inv continued
        cases killed with
        | error error => cases (io.pure_inv continued).1
        | ok value =>
          cases value
          obtain ⟨finishedAt, result, awaited, returned⟩ := io.bind_inv continued
          cases result with
          | error error => cases (io.pure_inv returned).1
          | ok result =>
            cases result with
            | none => cases (io.pure_inv returned).1
            | some receipt =>
              obtain ⟨_, unchanged⟩ := io.pure_inv returned
              cases unchanged
              exact await_released_provenance io runtime registration registration.authority.settings.killTimeout
                beforeProbe mayRelease killedAt after receipt awaited

theorem terminate_observing_root_origin (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (custody : Memory.Boundary State world io)
    (cache : Memory.Boundary Registration.ReleaseCache world io)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (before after : world)
    (execution : io.execute (registration.terminateObservingRootReady beforeProbe mayRelease) before (.ok ()) after) :
    ∃ (first last : world) (initial final : State),
      registration.CustodyCell (fun mutex => custody.enter mutex before first ∧
        custody.leave mutex last after ∧ custody.contents mutex first initial ∧ custody.contents mutex last final) ∧
      ((initial.phase = .closed ∧ final = initial ∧
        ∃ receipt, registration.ReadsRelease io first (.ok receipt) last) ∨
      (initial.phase = .registered ∧ final = (acknowledgeRelease initial).state ∧
        ∃ (releasedAt publishedAt : world) (receipt : ReleaseEffects.Released registration.token),
          ReleaseInvocation io registration mayRelease releasedAt ∧
          registration.ReleaseCell (fun mutex => cache.enter mutex releasedAt publishedAt ∧
            cache.leave mutex publishedAt last ∧
            cache.contents mutex publishedAt (some ⟨registration.token, receipt⟩)))) := by
  obtain ⟨first, last, initial, final, locked, ran⟩ := finish_has_locked_execution io custody registration
    (registration.terminateRegistered beforeProbe mayRelease) before after execution
  refine ⟨first, last, initial, final, locked, ?_⟩
  rcases finish_body_cached_or_fresh io custody cache catching registration
      (registration.terminateRegistered beforeProbe mayRelease) (first, initial) (last, final) ran with
    cached | ⟨registered, finalEq, releasedAt, cacheFirst, cacheLast, receipt, acted, sameWorld, published⟩
  · exact .inl cached
  · cases sameWorld
    exact .inr ⟨registered, finalEq, releasedAt, cacheFirst, receipt,
      terminate_registered_provenance io runtime registration beforeProbe mayRelease first releasedAt receipt acted,
      published⟩

private theorem terminate_registered_frame (io : MonadSemantics IO ResourceState)
    (wire : WireResourceFrames.Control io) (registration : Registration)
    (beforeProbe : IO Unit) (mayRelease : IO Bool) (schedule : ScheduleFrames io beforeProbe mayRelease)
    (before after : ResourceState) (receipt : ReleaseEffects.Released registration.token)
    (execution : io.execute (registration.terminateRegistered beforeProbe mayRelease) before (.ok receipt) after) :
    ResourceAdvance [] before after := by
  obtain ⟨signaledAt, signaled, ran, continued⟩ := io.bind_inv execution
  have signalFrame := registration_signal_frame io wire registration .term before signaledAt signaled ran
  cases signaled with
  | error error => cases (io.pure_inv continued).1
  | ok value =>
    cases value
    obtain ⟨awaitedAt, result, awaited, continued⟩ := io.bind_inv continued
    have awaitFrame := await_released_frame io wire registration registration.authority.settings.termTimeout
      beforeProbe mayRelease schedule signaledAt awaitedAt result awaited
    have initialFrame := signalFrame.trans [] _ _ _ awaitFrame
    cases result with
    | error error => cases (io.pure_inv continued).1
    | ok result =>
      cases result with
      | some receipt =>
        have unchanged := (io.pure_inv continued).2
        exact unchanged ▸ initialFrame
      | none =>
        obtain ⟨killedAt, killed, killedIO, continued⟩ := io.bind_inv continued
        have killFrame := registration_signal_frame io wire registration .kill awaitedAt killedAt killed killedIO
        cases killed with
        | error error => cases (io.pure_inv continued).1
        | ok value =>
          cases value
          obtain ⟨finishedAt, result, awaited, returned⟩ := io.bind_inv continued
          have finalFrame := await_released_frame io wire registration registration.authority.settings.killTimeout
            beforeProbe mayRelease schedule killedAt finishedAt result awaited
          have unchanged : after = finishedAt := by
            split at returned <;> exact (io.pure_inv returned).2
          exact unchanged ▸ ((initialFrame.trans [] _ _ _ killFrame).trans [] _ _ _ finalFrame)

theorem terminate_observing_root_frame (io : MonadSemantics IO ResourceState)
    (wire : WireResourceFrames.Control io)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (cache : Memory.Boundary Registration.ReleaseCache ResourceState io) (cacheFrames : CellFrames io cache)
    (catching : CatchBoundary (Std.AtomicT State IO) custody.atomic)
    (registration : Registration) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (schedule : ScheduleFrames io beforeProbe mayRelease) (before after : ResourceState)
    (execution : io.execute (registration.terminateObservingRootReady beforeProbe mayRelease) before (.ok ()) after) :
    ResourceAdvance [] before after :=
  finish_frame io custody custodyFrames cache cacheFrames catching registration
    (registration.terminateRegistered beforeProbe mayRelease)
    (terminate_registered_frame io wire registration beforeProbe mayRelease schedule) before after execution

abbrev AbortCache := Option (Σ token, Guard.Client.Client.Acknowledged (.abort token))

private theorem retained_abort_frame (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary AbortCache ResourceState io) (frames : CellFrames io memory)
    (authority : Process.Guard.Registration.Authority) (before after : ResourceState)
    (result : Except Error (Guard.Client.Client.Acknowledged (.abort authority.token)))
    (execution : io.execute (TentativeRegistration.retainedAbort authority) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨readAt, cached, read, returned⟩ := io.bind_inv execution
  have unchanged : after = readAt := by
    cases cached with
    | none => exact (io.pure_inv returned).2
    | some cached =>
      rcases cached with ⟨token, receipt⟩
      dsimp only at returned
      split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  exact cell_get_frame io memory frames authority.abortEvidence before after cached read

theorem abort_receipt_frame (io : MonadSemantics IO ResourceState)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (cache : Memory.Boundary AbortCache ResourceState io) (cacheFrames : CellFrames io cache)
    (tentative : TentativeRegistration) (before after : ResourceState)
    (receipt : Guard.Client.Client.Acknowledged (.abort tentative.token))
    (execution : io.execute tentative.abortReceipt before (.ok receipt) after) : ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := custody.lock_inv execution
  obtain ⟨readAt, current, read, continued⟩ := custody.atomic.bind_inv ran
  obtain ⟨same, unchanged⟩ := custody.get_inv read
  cases unchanged
  have bodyFrame : ResourceAdvance [] first last := by
    split at continued
    · obtain ⟨_, read⟩ := custody.lift_inv continued
      exact retained_abort_frame io cache cacheFrames tentative.authority first last (.ok receipt) read
    · cases (custody.atomic.pure_inv continued).1
    · cases (custody.atomic.pure_inv continued).1
  exact ((custodyFrames.enter _ _ _ entered).trans [] _ _ _ bodyFrame).trans [] _ _ _
    (custodyFrames.leave _ _ _ left)

theorem abort_frame (io : MonadSemantics IO ResourceState) (wire : WireResourceFrames.Control io)
    (custody : Memory.Boundary State ResourceState io) (custodyFrames : CellFrames io custody)
    (cache : Memory.Boundary AbortCache ResourceState io) (cacheFrames : CellFrames io cache)
    (tentative : TentativeRegistration) (before after : ResourceState)
    (execution : io.execute tentative.abort before (.ok ()) after) : ResourceAdvance [] before after := by
  obtain ⟨finishedAt, result, ran, returned⟩ := io.bind_inv execution
  cases result with
  | error error =>
    dsimp only at returned
    split at returned <;>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv returned <;>
      cases (io.pure_inv impossible).1
  | ok value =>
    cases value
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := custody.lock_inv ran
    have bodyFrame : ResourceAdvance [] first last := by
      obtain ⟨readAt, current, read, continued⟩ := custody.atomic.bind_inv ran
      obtain ⟨same, unchanged⟩ := custody.get_inv read
      cases unchanged
      dsimp only at continued
      split at continued
      · obtain ⟨releasedAt, result, released, returned⟩ := custody.atomic.bind_inv continued
        obtain ⟨_, released⟩ := custody.lift_inv released
        have unchanged := congrArg Prod.fst (custody.atomic.pure_inv returned).2
        dsimp only at unchanged
        exact unchanged ▸ retained_abort_frame io cache cacheFrames tentative.authority first releasedAt.1 result released
      · cases (custody.atomic.pure_inv continued).1
      · obtain ⟨acknowledgedAt, result, acknowledged, continued⟩ := custody.atomic.bind_inv continued
        obtain ⟨_, acknowledged⟩ := custody.lift_inv acknowledged
        have acknowledgedFrame := wire.acknowledge io tentative.authority.client (.abort tentative.token)
          "unexpected ABORT response" first acknowledgedAt.1 result acknowledged
        cases result with
        | error error =>
          obtain ⟨_, _, _, impossible⟩ := custody.atomic.bind_inv continued
          cases (custody.atomic.pure_inv impossible).1
        | ok receipt =>
          obtain ⟨publishedAt, ignored, published, continued⟩ := custody.atomic.bind_inv continued
          cases ignored
          obtain ⟨_, published⟩ := custody.lift_inv published
          have cacheFrame := cell_set_frame io cache cacheFrames tentative.authority.abortEvidence
            (some ⟨tentative.token, receipt⟩) acknowledgedAt.1 publishedAt.1 published
          obtain ⟨settledAt, ignored, settled, returned⟩ := custody.atomic.bind_inv continued
          cases ignored
          have unchanged := congrArg Prod.fst ((custody.atomic.pure_inv returned).2.trans (custody.set_inv settled))
          dsimp only at unchanged
          exact unchanged ▸ acknowledgedFrame.trans [] _ _ _ cacheFrame
    exact ((custodyFrames.enter _ _ _ entered).trans [] _ _ _ bodyFrame).trans [] _ _ _
      (custodyFrames.leave _ _ _ left)

end Process.RegistrationEpoch
