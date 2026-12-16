module

public import Process.SessionClientCursor
import all Process.SessionClientCursor
import all Process.SessionSource
import all Process.SessionTerminal
import all Process.SourceHistory
import all Process.ChannelEpoch
import all Process.Guard.Client

public section

namespace Process.SessionClientHistory

open Process.Effect Process.SourceHistory Process.SessionSource Process.SessionClientCursor
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

variable {world : Type}

theorem observations_publish (io : MonadSemantics IO world)
    (before after : world × ProtocolState) (trace : List (Event RequestEffects.Operation))
    (observed : Observes (ChannelEpoch.ClientStep io) before trace after) :
    after.2 = published before.2 trace := by
  induction observed with
  | nil => rfl
  | @cons first resultType operation result middle tail last step rest ih =>
    cases operation with
    | publish value =>
      change middle = (first.1, value) at step
      simpa only [published, List.foldl_cons, update, updateOperation, step] using ih
    | write descriptor bytes =>
      simpa only [published, List.foldl_cons, update, updateOperation, step.1] using ih
    | read descriptor =>
      simpa only [published, List.foldl_cons, update, updateOperation, step.1] using ih
    | close descriptor =>
      simpa only [published, List.foldl_cons, update, updateOperation, step.1] using ih

private theorem fail_invocation_nonready (descriptor : Fd) (state initial : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) (operation : RequestEffects.Operation α)
    (initialNonready : initial.phase ≠ .ready)
    (invoked : Invokes (RequestEffects.fail descriptor state error) trace operation) :
    (published initial trace).phase ≠ .ready := by
  cases invoked with
  | here => exact initialNonready
  | step rest =>
    cases rest with
    | here =>
      change state.fail.phase ≠ .ready
      exact SessionTerminal.fail_not_ready state
    | step rest => cases rest

theorem ready_invocation_has_no_prior_calls (descriptor : Fd) (initial : ProtocolState) (request : Request)
    (trace : List (Event RequestEffects.Operation)) (operation : RequestEffects.Operation α)
    (invoked : Invokes (RequestEffects.program descriptor initial request) trace operation)
    (ready : (published initial trace).phase = .ready) : trace = [] := by
  unfold RequestEffects.program at invoked
  split at invoked
  · cases invoked
  · unfold RequestEffects.transaction at invoked
    split at invoked
    · cases invoked
    · rename_i awaiting began
      have phase := (ProtocolState.begin_issues_exactly_one initial awaiting began).1
      have nonready : awaiting.phase ≠ .ready := by simp only [phase]; decide
      cases invoked with
      | here => rfl
      | step afterPublish =>
        cases afterPublish with
        | here => exact False.elim (nonready ready)
        | step afterWrite =>
          rename_i written
          cases written with
          | error error =>
            exact False.elim (fail_invocation_nonready _ _ _ _ _ _ nonready afterWrite ready)
          | ok value =>
            cases value
            cases afterWrite with
            | here => exact False.elim (nonready ready)
            | step afterRead =>
              dsimp only at afterRead
              split at afterRead
              · exact False.elim (fail_invocation_nonready _ _ _ _ _ _ nonready afterRead ready)
              · split at afterRead
                · cases afterRead with
                  | here => exact False.elim (nonready ready)
                  | step rest => cases rest
                · cases afterRead with
                  | here => exact False.elim (nonready ready)
                  | step rest => cases rest
                · exact False.elim (fail_invocation_nonready _ _ _ _ _ _ nonready afterRead ready)

/-- A wire epoch ends at the ready publication, independently of whether the
enclosing critical section has returned. Its earlier calls are the original
request program's successful write and checked reply reader. -/
structure Epoch (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after : world × ProtocolState) where
  trace : List (Event RequestEffects.Operation)
  settlement : Settlement descriptor before.2 request after.2 trace
  invoked : Invokes (RequestEffects.program descriptor before.2 request) trace (.publish after.2)
  observed : Observes (ChannelEpoch.ClientStep io) before trace (after.1, settlement.awaiting)

theorem completed_last_invocation {Op : Type → Type} (program : Program Op α)
    (trace : List (Event Op)) (operation : Op β) (returned : β) (result : α)
    (executed : Executes program (trace ++ [⟨β, operation, returned⟩]) result) :
    Invokes program trace operation := by
  induction trace generalizing program with
  | nil => cases executed; exact .here
  | cons event tail ih =>
    cases executed with
    | call rest => exact .step (ih _ rest)

theorem Epoch.of_publication (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after calledAt : world × ProtocolState) (trace : List (Event RequestEffects.Operation))
    (ready : after.2.phase = .ready)
    (invoked : Invokes (RequestEffects.program descriptor before.2 request) trace (.publish after.2))
    (observed : Observes (ChannelEpoch.ClientStep io) before trace calledAt)
    (sameWorld : after.1 = calledAt.1) : Nonempty (Epoch io descriptor request before after) := by
  obtain ⟨settlement⟩ := ready_publication_has_reply descriptor before.2 after.2 request trace ready invoked
  have cell := observations_publish io before calledAt trace observed
  rw [settlement.earlier] at cell
  change calledAt.2 = settlement.awaiting at cell
  refine ⟨⟨trace, settlement, invoked, ?_⟩⟩
  simpa only [sameWorld, ← cell] using observed

theorem completed_ready_epoch (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after : world × ProtocolState) (trace : List (Event RequestEffects.Operation))
    (result : Except Error Result) (ready : after.2.phase = .ready)
    (executed : Executes (RequestEffects.program descriptor before.2 request) trace result)
    (observed : Observes (ChannelEpoch.ClientStep io) before trace after) :
    after = before ∨ Nonempty (Epoch io descriptor request before after) := by
  rcases SessionSource.source_request_classifies io descriptor request before after trace result executed observed with
    ⟨same, _⟩ | completed | terminal
  · exact .inl same
  · obtain ⟨awaiting, reply, received, began, accepted, value, exactTrace⟩ :=
      completed_response_source_sequence descriptor before.2 request trace result completed executed
    rw [exactTrace] at executed observed
    have selected := completed_last_invocation (RequestEffects.program descriptor before.2 request)
      [⟨_, .publish awaiting, ()⟩, ⟨_, .write descriptor request.encode, .ok ()⟩, ⟨_, .read descriptor, received⟩]
      (.publish awaiting.settle) () result executed
    cases observed with
    | cons publish rest => cases rest with
      | cons write rest => cases rest with
        | cons read rest => cases rest with
          | cons settle rest =>
            cases rest
            have sameCell := congrArg Prod.snd settle
            have sameWorld := congrArg Prod.fst settle
            change after.2 = awaiting.settle at sameCell
            rw [← sameCell] at selected
            exact .inr (Epoch.of_publication io descriptor request before after _ _ ready selected
              (.cons publish (.cons write (.cons read .nil))) sameWorld)
  · simp [ready] at terminal

theorem ready_request_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (ready : after.2.phase = .ready) (progressed : SourcePrefix io partialIO client request before after) :
    after = before ∨ Nonempty (Epoch io client.descriptor request before after) := by
  cases progressed with
  | initial same => exact .inl same
  | completed trace result executed observed =>
    exact completed_ready_epoch io client.descriptor request before after trace result ready executed observed
  | publication trace value calledAt selected observed sameWorld cell =>
    rcases cell with old | written
    · have publishedReady : (published before.2 trace).phase = .ready := by
        rw [← observations_publish io before calledAt trace observed, ← old]
        exact ready
      have empty := ready_invocation_has_no_prior_calls client.descriptor before.2 request trace _ selected publishedReady
      rw [empty] at observed
      cases observed
      exact .inl (Prod.ext sameWorld old)
    · rw [← written] at selected
      exact .inr (Epoch.of_publication io client.descriptor request before after calledAt trace ready selected observed sameWorld)
  | ioChild trace operation script child calledAt selected observed sameCell progressed =>
    have publishedReady : (published before.2 trace).phase = .ready := by
      rw [← observations_publish io before calledAt trace observed, ← sameCell]
      exact ready
    have empty := ready_invocation_has_no_prior_calls client.descriptor before.2 request trace operation selected publishedReady
    let ioCall : {α : Type} → RequestEffects.Operation α → Prop := fun {_} operation =>
      match operation with | .publish _ => False | _ => True
    have actual : ioCall operation := by cases child <;> trivial
    have source := SessionOrigins.invokes_where _ _ operation ioCall selected actual
    rw [empty] at source
    unfold RequestEffects.program at source
    split at source
    · cases source
    · unfold RequestEffects.transaction at source
      split at source
      · cases source
      · cases source with
        | here impossible => exact False.elim impossible

private theorem ready_set_fail_unchanged (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (before after : world × ProtocolState) (ready : after.2.phase = .ready)
    (progressed : partialMemory.atomic.progress (set before.2.fail) before after) : after = before := by
  rcases partialMemory.set_value progressed with unchanged | written
  · exact Prod.ext (partialMemory.set_inv progressed) unchanged
  · exact False.elim (SessionTerminal.fail_not_ready before.2 (written ▸ ready))

theorem ready_cleanup_prefix_unchanged (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (before after : world × ProtocolState) (ready : after.2.phase = .ready)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (.exceptionCleanup (client := client))) before after) :
    after = before := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · exact partialMemory.get_inv reading
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    rcases partialMemory.atomic.bind_inv continued with setting | ⟨setAt, ignored, written, continued⟩
    · exact ready_set_fail_unchanged io partialIO memory partialMemory before after ready setting
    · have value := memory.set_inv written
      subst setAt
      rcases partialMemory.atomic.bind_inv continued with closing | ⟨closedAt, closed, ran, projected⟩
      · exact False.elim (SessionTerminal.fail_not_ready before.2 (by
          simpa only [partialMemory.lift_value closing] using ready))
      · have cell := (memory.lift_inv ran).1
        have same := partialMemory.atomic.pure_inv projected
        exact False.elim (SessionTerminal.fail_not_ready before.2 (by simpa only [same, cell] using ready))

theorem ready_close_prefix_unchanged (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (before after : world × ProtocolState) (ready : after.2.phase = .ready)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (.close (client := client))) before after) :
    after = before := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · exact partialMemory.get_inv reading
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    split at continued
    · exact partialMemory.atomic.pure_inv continued
    · rcases partialMemory.atomic.bind_inv continued with setting | ⟨setAt, ignored, written, continued⟩
      · exact ready_set_fail_unchanged io partialIO memory partialMemory before after ready setting
      · have value := memory.set_inv written
        subst setAt
        rcases partialMemory.atomic.bind_inv continued with closing | ⟨closedAt, closed, ran, projected⟩
        · exact False.elim (SessionTerminal.fail_not_ready before.2 (by
            simpa only [partialMemory.lift_value closing, ProtocolState.close] using ready))
        · have cell := (memory.lift_inv ran).1
          cases closed with
          | error error =>
            have same := partialMemory.atomic.pure_inv projected
            exact False.elim (SessionTerminal.fail_not_ready before.2 (by
              simpa only [same, cell, ProtocolState.close] using ready))
          | ok value =>
            cases value
            have same := partialMemory.atomic.pure_inv projected
            exact False.elim (SessionTerminal.fail_not_ready before.2 (by
              simpa only [same, cell, ProtocolState.close] using ready))

theorem ready_operation_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (operation : ClientOperation client α) (before after : world × ProtocolState)
    (ready : after.2.phase = .ready)
    (progressed : partialMemory.atomic.progress operation.invoke before after) :
    after = before ∨ ∃ request, Nonempty (Epoch io client.descriptor request before after) := by
  cases operation with
  | request request =>
    rcases ready_request_prefix io partialIO client request before after ready
      (request_body_source_prefix io partialIO runtime partialRuntime memory partialMemory client request before after progressed)
      with same | epoch
    · exact .inl same
    · exact .inr ⟨request, epoch⟩
  | snapshot => exact .inl (partialMemory.get_inv progressed)
  | close => exact .inl (ready_close_prefix_unchanged io partialIO memory partialMemory client before after ready progressed)
  | exceptionCleanup => exact .inl (ready_cleanup_prefix_unchanged io partialIO memory partialMemory client before after ready progressed)

theorem Epoch.io_sequence (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after) :
    ∃ writtenAt,
      io.execute (Posix.writeAll descriptor request.encode) before.1 (.ok ()) writtenAt ∧
      io.execute (ReplyEffects.checked descriptor) writtenAt epoch.settlement.received after.1 := by
  rcases epoch with ⟨trace, ⟨awaiting, reply, received, began, value, settled, accepted, earlier⟩, invoked, observed⟩
  dsimp only at observed ⊢
  rw [earlier] at observed
  cases observed with
  | cons published rest =>
    change _ = (before.1, awaiting) at published
    subst published
    cases rest with
    | cons written rest => cases rest with
      | cons read rest =>
        cases rest
        exact ⟨_, written.2, read.2⟩

theorem Epoch.counts (io : MonadSemantics IO world) (descriptor : Fd) (request : Request)
    (before after : world × ProtocolState) (epoch : Epoch io descriptor request before after) :
    before.2.phase = .ready ∧ after.2.phase = .ready ∧
      after.2.issued = before.2.issued + 1 ∧ after.2.settled = before.2.settled + 1 := by
  have begins := ProtocolState.begin_issues_exactly_one _ _ epoch.settlement.began
  have settled := ProtocolState.settle_awaiting_closes_the_gap _ begins.1
  refine ⟨SessionSource.beginning_is_ready _ _ epoch.settlement.began, ?_, ?_, ?_⟩
  · rw [epoch.settlement.settled]; exact settled.1
  · rw [epoch.settlement.settled, SessionSource.settle_issued]; exact begins.2.1
  · rw [epoch.settlement.settled, SessionSource.settle_settled _ begins.1, begins.2.2]

/-- Consecutive ready publications, with the native worlds of every original
write and reply reader retained. Failed critical sections are not omitted. -/
inductive ReadyHistory (io : MonadSemantics IO world) (descriptor : Fd)
    (interference : world → world → Prop) :
    (world × ProtocolState) → Nat → (world × ProtocolState) → Prop where
  | initial : ReadyHistory io descriptor interference state 0 state
  | epoch {request : Request} : ReadyHistory io descriptor interference initial count before →
      Epoch io descriptor request before after → ReadyHistory io descriptor interference initial (count + 1) after
  | ambient : ReadyHistory io descriptor interference initial count (before, state) → interference before after →
      ReadyHistory io descriptor interference initial count (after, state)

theorem ready_sections_have_epochs (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (interference : world → world → Prop) (before after : world × ProtocolState)
    (sections : List (SourceSection (ClientOperation client)))
    (history : SourceSections memory.atomic exceptions ClientOperation.invoke interference before sections after)
    (ready : after.2.phase = .ready) :
    ∃ count, ReadyHistory io client.descriptor interference before count after := by
  induction history with
  | initial => exact ⟨0, .initial⟩
  | @call sections calledAt entry after history observed ih =>
    have progressed : partialMemory.atomic.progress entry.operation.invoke calledAt after := by
      rcases entry with ⟨resultType, operation, exit⟩
      cases exit with
      | returned value => exact partialMemory.atomic.returned observed
      | failed error => exact failures.failed observed
    have beforeReady : calledAt.2.phase = .ready := by
      by_cases prior : calledAt.2.phase = .ready
      · exact prior
      · exact False.elim (SessionTerminal.nonready_operation_prefix io partialIO memory partialMemory client entry.operation
          calledAt after prior progressed ready)
    obtain ⟨count, prior⟩ := ih beforeReady
    rcases ready_operation_prefix io partialIO runtime partialRuntime memory partialMemory client entry.operation
      calledAt after ready progressed with same | ⟨request, ⟨epoch⟩⟩
    · subst after; exact ⟨count, prior⟩
    · exact ⟨count + 1, .epoch prior epoch⟩
  | ambient history changed ih =>
    obtain ⟨count, prior⟩ := ih ready
    exact ⟨count, .ambient prior changed⟩

theorem ReadyHistory.counts (io : MonadSemantics IO world) (descriptor : Fd)
    (interference : world → world → Prop) (before after : world × ProtocolState) (count : Nat)
    (history : ReadyHistory io descriptor interference before count after)
    (ready : before.2.phase = .ready) :
    after.2.phase = .ready ∧ after.2.issued = before.2.issued + count ∧
      after.2.settled = before.2.settled + count := by
  induction history with
  | initial => exact ⟨ready, by omega, by omega⟩
  | epoch history epoch ih =>
    obtain ⟨_, phase, issued, settled⟩ := epoch.counts io descriptor _ _ _
    exact ⟨phase, by omega, by omega⟩
  | ambient history changed ih => exact ih

theorem ready_execution_has_epochs (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (interference : world → world → Prop) (before after : world × ProtocolState)
    (history : SourceExecution memory.atomic exceptions partialMemory.atomic
      (fun {α} (operation : ClientOperation client α) => operation.invoke) interference before after)
    (ready : after.2.phase = .ready) :
    ∃ count, ReadyHistory io client.descriptor interference before count after := by
  cases history with
  | idle history =>
    exact ready_sections_have_epochs io partialIO runtime partialRuntime memory partialMemory exceptions failures client
      interference before after _ history ready
  | @active sections acquired resultType operation current history progressed =>
    have priorReady : acquired.2.phase = .ready := by
      by_cases prior : acquired.2.phase = .ready
      · exact prior
      · exact False.elim (SessionTerminal.nonready_operation_prefix io partialIO memory partialMemory client operation
          acquired after prior progressed ready)
    obtain ⟨count, prior⟩ := ready_sections_have_epochs io partialIO runtime partialRuntime memory partialMemory
      exceptions failures client interference before acquired sections history priorReady
    rcases ready_operation_prefix io partialIO runtime partialRuntime memory partialMemory client operation
      acquired after ready progressed with same | ⟨request, ⟨epoch⟩⟩
    · subst after; exact ⟨count, prior⟩
    · exact ⟨count + 1, .epoch prior epoch⟩

/-- A ready private cell observed during an active or exited call has an
initialized history of actual completed wire epochs. Exceptional exits and
unreturned ready publications use the same classification. -/
theorem initialized_ready_has_epochs (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (allocation : Memory.AllocationBoundary ProtocolState world io memory)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (descriptor : Fd) (before initialized current : world)
    (created : io.execute (Client.ofDescriptor descriptor) before client initialized)
    (interference : world → world → Prop)
    (scope : MutexSourceScope ProtocolState world (ClientOperation client) ClientOperation.invoke)
    (native : SourcePrefixBoundary ProtocolState world (ClientOperation client) io memory exceptions partialMemory.atomic
      ClientOperation.invoke interference scope)
    (sourceScope : client.ProtocolCell (fun mutex => scope.covers mutex initialized current))
    (state : ProtocolState) (contents : client.ProtocolCell (fun mutex => memory.contents mutex current state))
    (ready : state.phase = .ready) :
    ∃ count, client.descriptor = descriptor ∧
      ReadyHistory io client.descriptor interference (initialized, ProtocolState.initial) count (current, state) ∧
      state.issued = count ∧ state.settled = count := by
  obtain ⟨same, _, _, allocated, initial, fresh⟩ :=
    ChannelEpoch.client_initializes_protocol io memory allocation descriptor before initialized client created
  have history := native.observed allocated sourceScope contents
  obtain ⟨count, epochs⟩ := ready_execution_has_epochs io partialIO runtime partialRuntime memory partialMemory
    exceptions failures client interference (initialized, ProtocolState.initial) (current, state) history ready
  have counted := epochs.counts io client.descriptor interference _ _ count rfl
  exact ⟨count, same, epochs, by simpa only [ProtocolState.initial, Nat.zero_add] using counted.2⟩

/-- Every actual completed public request acquires a ready cell justified by
all prior source calls, including definitive rejections and failed calls that
already published their checked settlement. -/
theorem completed_public_request_has_epoch_history (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (runtime : Machine.LoopBoundary io)
    (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary ProtocolState world io)
    (allocation : Memory.AllocationBoundary ProtocolState world io memory)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (descriptor : Fd) (before initialized callBefore after : world)
    (created : io.execute (Client.ofDescriptor descriptor) before client initialized)
    (interference : world → world → Prop)
    (scope : MutexSourceScope ProtocolState world (ClientOperation client) ClientOperation.invoke)
    (native : SourceMutexBoundary ProtocolState world (ClientOperation client) io memory exceptions
      ClientOperation.invoke interference scope)
    (sourceScope : client.ProtocolCell (fun mutex => ∀ acquired,
      memory.enter mutex callBefore acquired → scope.covers mutex initialized acquired))
    (request : Request) (returned : CheckedRequest client request)
    (completed : CompletedResponse request returned.val)
    (executed : io.execute (client.requestChecked request) callBefore returned after) :
    ∃ acquired released initial final count,
      client.descriptor = descriptor ∧
      client.ProtocolCell (fun mutex => memory.enter mutex callBefore acquired ∧ memory.leave mutex released after ∧
        memory.contents mutex acquired initial) ∧
      client.ExecutesRequestBody request memory.atomic (acquired, initial) returned (released, final) ∧
      ReadyHistory io client.descriptor interference (initialized, ProtocolState.initial) count (acquired, initial) ∧
      initial.phase = .ready ∧ initial.issued = count ∧ initial.settled = count := by
  obtain ⟨acquired, released, initial, final, sections, same, ready, locked, body, history, _⟩ :=
    completed_public_request_has_initialized_history io catching throwing memory allocation exceptions client descriptor
      before initialized callBefore after created interference scope native sourceScope request returned completed executed
  obtain ⟨count, epochs⟩ := ready_sections_have_epochs io partialIO runtime partialRuntime memory partialMemory
    exceptions failures client interference (initialized, ProtocolState.initial) (acquired, initial) sections history ready
  have counted := epochs.counts io client.descriptor interference _ _ count rfl
  obtain ⟨entered, left, journal, contents, extended⟩ := locked
  exact ⟨acquired, released, initial, final, count, same, ⟨entered, left, contents⟩, body, epochs, ready,
    by simpa only [ProtocolState.initial, Nat.zero_add] using counted.2⟩

theorem completed_body_epoch (io : MonadSemantics IO world) (memory : Memory.Boundary ProtocolState world io)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (returned : CheckedRequest client request) (completed : CompletedResponse request returned.val)
    (executed : client.ExecutesRequestBody request memory.atomic before returned after) :
    Nonempty (Epoch io client.descriptor request before after) := by
  obtain ⟨trace, followed, observed⟩ :=
    ChannelEpoch.requestBody_has_native_history io memory client request before after returned executed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ready, issued, _⟩ :=
    completed_response_io_sequence io memory client request before after returned completed executed
  rcases completed_ready_epoch io client.descriptor request before after trace returned.val ready followed observed with same | epoch
  · have impossible := congrArg (fun current => current.2.issued) same
    change after.2.issued = before.2.issued at impossible
    omega
  · exact epoch

end Process.SessionClientHistory
