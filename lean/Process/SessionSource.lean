module

public import Process.ChannelEpoch
public import Process.SourceHistory
import all Process.ChannelEpoch
import all Process.Guard.Client
import all ProcessGuard.Replies

public section

namespace Process.SessionSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client
open Process.SourceHistory

/-- Successful results and definitive server rejections both complete one wire epoch. -/
inductive CompletedResponse (request : Request) : Except Error Result → Prop where
  | success (result : Result) : CompletedResponse request (.ok result)
  | rejected (error : Errno) : CompletedResponse request (.error (.rejected request error))

def completedEpochs : Except Error Result → Nat
  | .ok _ | .error (.rejected _ _) => 1
  | .error _ => 0

theorem CompletedResponse.epochs {request : Request} {result : Except Error Result}
    (completed : CompletedResponse request result) :
    completedEpochs result = 1 := by
  cases completed <;> rfl

private theorem fail_returns_error (descriptor : Fd) (state : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) (result : Except Error Result)
    (execution : Executes (RequestEffects.fail descriptor state error) trace result) : result = .error error := by
  cases execution with
  | call execution => cases execution with
    | call execution => cases execution; rfl

private theorem reply_step_not_rejected (descriptor : Fd) (state : ResponseAccumulator)
    (request : Request) (error : Errno) (trace : List (Event ReplyEffects.Operation)) :
    ¬ Executes (ReplyEffects.step descriptor state) trace (.inl (.error (.rejected request error))) := by
  intro execution
  cases execution with
  | call execution =>
      rename_i tail result
      cases result with
      | error error =>
          dsimp only at execution
          split at execution <;> cases execution
      | ok bytes =>
          dsimp only at execution
          split at execution
          · cases execution
          · split at execution
            · cases execution
            · split at execution <;> cases execution

theorem reply_reader_never_returns_rejection (descriptor : Fd) (state : ResponseAccumulator)
    (request : Request) (error : Errno) (trace : List (Event ReplyEffects.Operation)) :
    ¬ (ReplyEffects.machine descriptor).Executes state trace (.error (.rejected request error)) := by
  intro execution
  generalize resultEq : (Except.error (.rejected request error) : Except Error Reply) = result at execution
  induction execution with
  | done execution =>
      cases resultEq
      exact reply_step_not_rejected descriptor _ request error _ execution
  | next first rest ih => exact ih resultEq

private theorem rejected_corresponds (descriptor : Fd) (state : ProtocolState)
    (request : Request) (error : Errno) (trace : List (Event RequestEffects.Operation))
    (execution : Executes (RequestEffects.program descriptor state request) trace
      (.error (.rejected request error))) :
    ∃ awaiting reply received,
      state.beginRequest = .ok awaiting ∧
      checkReply request reply = .error (.rejected request error) ∧ received.val = .ok reply ∧
      trace = [⟨_, .publish awaiting, ()⟩,
        ⟨_, .write descriptor request.encode, .ok ()⟩,
        ⟨_, .read descriptor, received⟩, ⟨_, .publish awaiting.settle, ()⟩] := by
  unfold RequestEffects.program at execution
  split at execution
  · cases execution
  · unfold RequestEffects.transaction at execution
    split at execution
    · rename_i failure refused
      cases execution
      rcases state with ⟨phase, issued, settled, accounting⟩
      cases phase <;> simp [ProtocolState.beginRequest] at refused
    · rename_i awaiting began
      cases execution with
      | call execution =>
          cases execution with
          | call execution =>
              rename_i tail written
              cases written with
              | error failure => cases fail_returns_error _ _ _ _ _ execution
              | ok value =>
                  cases value
                  cases execution with
                  | call execution =>
                      rename_i tail received
                      dsimp only at execution
                      generalize returned : received.val = response at execution
                      cases response with
                      | error failure =>
                          have same := fail_returns_error _ _ _ _ _ execution
                          cases same
                          obtain ⟨reads, read⟩ := received.property
                          rw [returned] at read
                          exact False.elim (reply_reader_never_returns_rejection descriptor _ request error reads read)
                      | ok reply =>
                          dsimp only at execution
                          split at execution
                          · cases execution with
                            | call execution => cases execution
                          · rename_i rejectedRequest rejectedError checked
                            cases execution with
                            | call execution =>
                                cases execution
                                exact ⟨awaiting, reply, received, began, checked, returned, rfl⟩
                          · rename_i other checked unmatched
                            have same := fail_returns_error _ _ _ _ _ execution
                            cases same
                            exact False.elim (checked request error rfl)

theorem completed_response_source_sequence (descriptor : Fd) (state : ProtocolState)
    (request : Request) (trace : List (Event RequestEffects.Operation)) (result : Except Error Result)
    (completed : CompletedResponse request result)
    (execution : Executes (RequestEffects.program descriptor state request) trace result) :
    ∃ awaiting reply received,
      state.beginRequest = .ok awaiting ∧ checkReply request reply = result ∧ received.val = .ok reply ∧
      trace = [⟨_, .publish awaiting, ()⟩,
        ⟨_, .write descriptor request.encode, .ok ()⟩,
        ⟨_, .read descriptor, received⟩, ⟨_, .publish awaiting.settle, ()⟩] := by
  cases completed with
  | success result =>
      obtain ⟨awaiting, reply, began, accepted, _, received, read, exactTrace⟩ :=
        RequestEffects.success_corresponds descriptor state request trace result execution
      exact ⟨awaiting, reply, received, began, accepted, read, exactTrace⟩
  | rejected error => exact rejected_corresponds descriptor state request error trace execution

private theorem settle_issued (state : ProtocolState) : state.settle.issued = state.issued := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> rfl

private theorem settle_settled (state : ProtocolState) (awaiting : state.phase = .awaiting) :
    state.settle.settled = state.settled + 1 := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp_all [ProtocolState.settle]

theorem completed_response_io_sequence (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (returned : CheckedRequest client request) (completed : CompletedResponse request returned.val)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after) :
    ∃ (awaiting : ProtocolState) (reply : Reply) (writtenAt : world)
      (received : {value : Except Error Reply //
        ∃ trace, (ReplyEffects.machine client.descriptor).Executes ResponseAccumulator.empty trace value}),
      before.2.beginRequest = .ok awaiting ∧ checkReply request reply = returned.val ∧ received.val = .ok reply ∧
      io.execute (Posix.writeAll client.descriptor request.encode) before.1 (.ok ()) writtenAt ∧
      io.execute (ReplyEffects.checked client.descriptor) writtenAt received after.1 ∧
      after.2 = awaiting.settle ∧ after.2.phase = .ready ∧
      after.2.issued = before.2.issued + 1 ∧ after.2.settled = before.2.settled + 1 := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.requestBody_has_native_history io memory
    client request before after returned execution
  obtain ⟨awaiting, reply, received, began, accepted, value, exactTrace⟩ :=
    completed_response_source_sequence client.descriptor before.2 request trace returned.val completed followed
  rw [exactTrace] at observed
  cases observed with
  | cons published rest =>
      change _ = (before.1, awaiting) at published
      subst published
      cases rest with
      | cons written rest =>
          obtain ⟨writeCell, write⟩ := written
          cases rest with
          | cons read rest =>
              obtain ⟨readCell, read⟩ := read
              cases rest with
              | cons settled rest =>
                  cases rest
                  change _ = (_, awaiting.settle) at settled
                  have worldEq := congrArg Prod.fst settled
                  have cellEq := congrArg Prod.snd settled
                  have issued := ProtocolState.begin_issues_exactly_one _ _ began
                  refine ⟨awaiting, reply, _, received, began, accepted, value, write, ?_, cellEq, ?_, ?_, ?_⟩
                  · simpa only [worldEq] using read
                  · rw [cellEq]
                    exact (ProtocolState.settle_awaiting_closes_the_gap awaiting issued.1).1
                  · rw [cellEq]
                    exact (settle_issued awaiting).trans issued.2.1
                  · rw [cellEq]
                    rw [settle_settled awaiting issued.1, issued.2.2]

private theorem failed_source_terminal (io : MonadSemantics IO world)
    (descriptor : Fd) (state : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) (returned : Except Error Result)
    (before after : world × ProtocolState)
    (execution : Executes (RequestEffects.fail descriptor state error) trace returned)
    (observed : Observes (ChannelEpoch.ClientStep io) before trace after) :
    after.2.phase = .terminal := by
  cases execution with
  | call execution => cases execution with
    | call execution =>
        cases execution
        cases observed with
        | cons published rest => cases rest with
          | cons closed rest =>
              cases rest
              change _ = (before.1, state.fail) at published
              obtain ⟨same, _⟩ := closed
              rw [same, congrArg Prod.snd published]
              rcases state with ⟨phase, issued, settled, accounting⟩
              cases phase <;> rfl

private theorem source_request_classifies (io : MonadSemantics IO world)
    (descriptor : Fd) (request : Request) (before after : world × ProtocolState)
    (trace : List (Event RequestEffects.Operation)) (returned : Except Error Result)
    (execution : Executes (RequestEffects.program descriptor before.2 request) trace returned)
    (observed : Observes (ChannelEpoch.ClientStep io) before trace after) :
    (after = before ∧ completedEpochs returned = 0) ∨
      CompletedResponse request returned ∨ after.2.phase = .terminal := by
  unfold RequestEffects.program at execution
  split at execution
  · cases execution; cases observed; exact .inl ⟨rfl, rfl⟩
  · unfold RequestEffects.transaction at execution
    split at execution
    · rename_i error refused
      cases execution; cases observed
      refine .inl ⟨rfl, ?_⟩
      rcases before with ⟨native, state⟩
      rcases state with ⟨phase, issued, settled, accounting⟩
      cases phase <;> simp [ProtocolState.beginRequest] at refused
      all_goals cases refused; rfl
    · cases execution with
      | call execution =>
        cases observed with
        | cons published observed =>
          cases execution with
          | call execution =>
            rename_i written
            cases observed with
            | cons write observed =>
              cases written with
              | error error => exact .inr (.inr (failed_source_terminal io _ _ _ _ _ _ _ execution observed))
              | ok value =>
                cases value
                cases execution with
                | call execution =>
                  rename_i received
                  cases observed with
                  | cons read observed =>
                    dsimp only at execution
                    split at execution
                    · exact .inr (.inr (failed_source_terminal io _ _ _ _ _ _ _ execution observed))
                    · rename_i reply replyEq
                      split at execution
                      · cases execution with
                        | call execution => cases execution; exact .inr (.inl (.success _))
                      · rename_i rejected error checked
                        cases execution with
                        | call execution =>
                          cases execution
                          have same : rejected = request := by
                            cases reply <;> simp_all [checkReply]
                            all_goals split at checked <;> cases checked
                          subst rejected
                          exact .inr (.inl (.rejected _))
                      · exact .inr (.inr (failed_source_terminal io _ _ _ _ _ _ _ execution observed))

/-- Returned source requests either leave the cell unchanged, complete an epoch,
or terminally close it. A definitive server rejection is a completed epoch. -/
theorem returned_request_classifies (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io) (client : Client) (request : Request)
    (before after : world × ProtocolState) (returned : CheckedRequest client request)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after) :
    after = before ∨
      (CompletedResponse request returned.val ∧ after.2.phase = .ready ∧
        after.2.issued = before.2.issued + 1 ∧ after.2.settled = before.2.settled + 1) ∨
      after.2.phase = .terminal := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.requestBody_has_native_history io memory
    client request before after returned execution
  rcases source_request_classifies io client.descriptor request before after trace returned.val followed observed with
    same | completed | terminal
  · exact .inl same.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, ready, issued, settled⟩ :=
      completed_response_io_sequence io memory client request before after returned completed execution
    exact .inr (.inl ⟨completed, ready, issued, settled⟩)
  · exact .inr (.inr terminal)

private theorem terminal_source_unchanged (descriptor : Fd) (request : Request)
    (state : ProtocolState) (terminal : state.phase = .terminal)
    (trace : List (Event RequestEffects.Operation)) (result : Except Error Result)
    (execution : Executes (RequestEffects.program descriptor state request) trace result) :
    trace = [] ∧ completedEpochs result = 0 := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  dsimp only at terminal
  cases terminal
  unfold RequestEffects.program at execution
  split at execution
  · cases execution; exact ⟨rfl, rfl⟩
  · simp only [RequestEffects.transaction, ProtocolState.beginRequest] at execution
    cases execution; exact ⟨rfl, rfl⟩

theorem terminal_request_unchanged (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io) (client : Client) (request : Request)
    (before after : world × ProtocolState) (returned : CheckedRequest client request)
    (terminal : before.2.phase = .terminal)
    (execution : client.ExecutesRequestBody request memory.atomic before returned after) :
    after = before ∧ completedEpochs returned.val = 0 := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.requestBody_has_native_history io memory
    client request before after returned execution
  obtain ⟨empty, count⟩ := terminal_source_unchanged client.descriptor request before.2 terminal trace returned.val followed
  subst trace
  cases observed
  exact ⟨rfl, count⟩


/-- Every action submitted to a client's private protocol mutex. -/
inductive ClientOperation (client : Client) : Type → Type where
  | request (request : Request) : ClientOperation client (CheckedRequest client request)
  | snapshot : ClientOperation client ProtocolState
  | close : ClientOperation client (Except Error Unit)
  | exceptionCleanup : ClientOperation client Unit

def ClientOperation.invoke {client : Client} : ClientOperation client α → Std.AtomicT ProtocolState IO α
  | .request command => requestBody client command
  | .snapshot => get
  | .close => do
      let current ← get
      if current.phase == .terminal then pure (.ok ())
      else
        set current.close
        match ← Posix.close client.descriptor with
        | .ok () => pure (.ok ())
        | .error error => pure (.error (.transport error))
  | .exceptionCleanup => do
      let current ← get
      set current.fail
      discard <| Posix.close client.descriptor

theorem snapshot_source (client : Client) :
    client.ProtocolCell (fun mutex =>
      client.snapshot = mutex.atomically (ClientOperation.invoke (client := client) .snapshot)) := by
  unfold Client.ProtocolCell
  rfl

theorem close_source (client : Client) :
    client.ProtocolCell (fun mutex =>
      client.close = mutex.atomically (ClientOperation.invoke (client := client) .close)) := by
  unfold Client.ProtocolCell
  rfl

theorem request_checked_source (client : Client) (request : Request) :
    client.ProtocolCell (fun mutex => client.requestChecked request =
      tryCatch (mutex.atomically (ClientOperation.invoke (.request request)))
        (fun exception => do
          mutex.atomically (ClientOperation.invoke (client := client) .exceptionCleanup)
          throw exception)) := by
  unfold Client.ProtocolCell
  rfl

private theorem failed_phase (state : ProtocolState) : state.fail.phase = .terminal := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> rfl

theorem cleanup_ends_terminal (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io) (client : Client)
    (before after : world × ProtocolState) (returned : Unit)
    (execution : memory.atomic.execute (ClientOperation.invoke (.exceptionCleanup (client := client)))
      before returned after) : after.2.phase = .terminal := by
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  subst current; subst readAt
  obtain ⟨setAt, ignored, written, continued⟩ := memory.atomic.bind_inv continued
  have value := memory.set_inv written
  subst setAt
  obtain ⟨closedAt, closed, closedRun, done⟩ := memory.atomic.bind_inv continued
  obtain ⟨same, unchanged⟩ := memory.atomic.pure_inv done
  subst after
  have cell := (memory.lift_inv closedRun).1
  rw [cell]
  exact failed_phase before.2

theorem close_ends_terminal (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io) (client : Client)
    (before after : world × ProtocolState) (returned : Except Error Unit)
    (execution : memory.atomic.execute (ClientOperation.invoke (.close (client := client)))
      before returned after) : after.2.phase = .terminal := by
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv execution
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  subst current; subst readAt
  split at continued
  · rename_i terminal
    obtain ⟨_, same⟩ := memory.atomic.pure_inv continued
    subst after
    cases phaseEq : before.2.phase with
    | ready => rw [phaseEq] at terminal; change false = true at terminal; cases terminal
    | awaiting => rw [phaseEq] at terminal; change false = true at terminal; cases terminal
    | terminal => rfl
  · obtain ⟨setAt, ignored, written, continued⟩ := memory.atomic.bind_inv continued
    have value := memory.set_inv written
    subst setAt
    obtain ⟨closedAt, closed, closedRun, done⟩ := memory.atomic.bind_inv continued
    have cell := (memory.lift_inv closedRun).1
    cases closed with
    | error error =>
      obtain ⟨_, same⟩ := memory.atomic.pure_inv done
      subst after
      rw [cell]
      exact failed_phase before.2
    | ok value =>
      cases value
      obtain ⟨_, same⟩ := memory.atomic.pure_inv done
      subst after
      rw [cell]
      exact failed_phase before.2


def ClientOperation.epochs : (operation : ClientOperation client α) → α → Nat
  | .request _, returned => completedEpochs returned.val
  | .snapshot, _ | .close, _ | .exceptionCleanup, _ => 0

def SourceSection.epochs (entry : SourceSection (ClientOperation client)) : Nat :=
  match entry.exit with
  | .returned value => entry.operation.epochs value
  | .failed _ => 0

def ProtocolCount (epochs : Nat) (state : ProtocolState) : Prop :=
  state.phase = .terminal ∨
    (state.phase = .ready ∧ state.issued = epochs ∧ state.settled = epochs)

private theorem returned_operation_count (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io) (client : Client)
    (operation : ClientOperation client α) (before after : world × ProtocolState)
    (returned : α) (epochs : Nat) (initial : ProtocolCount epochs before.2)
    (execution : memory.atomic.execute operation.invoke before returned after) :
    ProtocolCount (epochs + operation.epochs returned) after.2 := by
  cases operation with
  | request request =>
    rcases initial with terminal | ready
    · have unchanged := terminal_request_unchanged io memory client request before after returned terminal execution
      exact .inl (unchanged.1 ▸ terminal)
    · obtain ⟨trace, followed, observed⟩ := ChannelEpoch.requestBody_has_native_history io memory
        client request before after returned execution
      rcases source_request_classifies io client.descriptor request before after trace returned.val followed observed with
        ⟨same, noEpoch⟩ | completed | terminal
      · subst after
        exact .inr ⟨ready.1, by simpa [ClientOperation.epochs, noEpoch] using ready.2.1,
          by simpa [ClientOperation.epochs, noEpoch] using ready.2.2⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, phase, issued, settled⟩ :=
          completed_response_io_sequence io memory client request before after returned completed execution
        exact .inr ⟨phase, by simpa [ClientOperation.epochs, completed.epochs, ready.2.1] using issued,
          by simpa [ClientOperation.epochs, completed.epochs, ready.2.2] using settled⟩
      · exact .inl terminal
  | snapshot =>
    have same := (memory.get_inv execution).2
    subst after
    simpa [ClientOperation.epochs] using initial
  | close => exact .inl (close_ends_terminal io memory client before after returned execution)
  | exceptionCleanup => exact .inl (cleanup_ends_terminal io memory client before after returned execution)


theorem acquired_client_source_history (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io)
    (allocation : Memory.AllocationBoundary ProtocolState world io memory)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (client : Client) (descriptor : Fd) (before initialized callBefore acquired : world)
    (created : io.execute (Client.ofDescriptor descriptor) before client initialized)
    (interference : world → world → Prop)
    (scope : MutexSourceScope ProtocolState world (ClientOperation client) ClientOperation.invoke)
    (native : SourceMutexBoundary ProtocolState world (ClientOperation client) io memory exceptions
      ClientOperation.invoke interference scope)
    (sourceScope : client.ProtocolCell (fun mutex => scope.covers mutex initialized acquired))
    (entered : client.ProtocolCell (fun mutex => memory.enter mutex callBefore acquired)) :
    ∃ sections state, client.descriptor = descriptor ∧
      client.ProtocolCell (fun mutex => native.journal mutex initialized sections acquired ∧
        memory.contents mutex acquired state) ∧
      SourceSections memory.atomic exceptions ClientOperation.invoke interference
        (initialized, ProtocolState.initial) sections (acquired, state) := by
  obtain ⟨same, _, _, allocated, initial, fresh⟩ :=
    ChannelEpoch.client_initializes_protocol io memory allocation descriptor before initialized client created
  obtain ⟨sections, state, journal, contents⟩ := native.acquired allocated sourceScope entered
  exact ⟨sections, state, same, ⟨journal, contents⟩, native.ordered journal initial contents⟩

theorem returned_client_history_counts (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (client : Client) (interference : world → world → Prop)
    (before after : world × ProtocolState) (sections : List (SourceSection (ClientOperation client)))
    (history : SourceSections memory.atomic exceptions ClientOperation.invoke interference before sections after)
    (initial : ProtocolCount 0 before.2)
    (allReturned : ∀ entry ∈ sections, entry.Returned) :
    ProtocolCount (sections.map SourceSection.epochs).sum after.2 := by
  induction history with
  | initial => simpa using initial
  | @call sections before entry after history observed ih =>
    have prior := ih (fun entry member => allReturned entry (List.mem_append_left _ member))
    have thisReturned := allReturned entry (List.mem_append_right _ (by simp))
    rcases entry with ⟨result, operation, exit⟩
    cases exit with
    | failed error => exact False.elim thisReturned
    | returned value =>
      have counted := returned_operation_count io memory client operation before after value _ prior observed
      simpa [List.map_append, SourceSection.epochs] using counted
  | ambient history changed ih => exact ih allReturned

private theorem beginning_is_ready (state awaiting : ProtocolState)
    (began : state.beginRequest = .ok awaiting) : state.phase = .ready := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp_all [ProtocolState.beginRequest]

/-- An actual completed public call acquired a ready source-derived cell. The
full native journal includes exceptional exits; the count formula below is
specialized to histories whose critical sections all returned. -/
theorem completed_public_request_has_initialized_history (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary ProtocolState world io)
    (allocation : Memory.AllocationBoundary ProtocolState world io memory)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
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
    ∃ acquired released initial final sections,
      client.descriptor = descriptor ∧ initial.phase = .ready ∧
      client.ProtocolCell (fun mutex =>
        memory.enter mutex callBefore acquired ∧ memory.leave mutex released after ∧
        native.journal mutex initialized sections acquired ∧ memory.contents mutex acquired initial ∧
        native.journal mutex initialized
          (sections ++ [⟨_, .request request, .returned returned⟩]) after) ∧
      client.ExecutesRequestBody request memory.atomic (acquired, initial) returned (released, final) ∧
      SourceSections memory.atomic exceptions ClientOperation.invoke interference
        (initialized, ProtocolState.initial) sections (acquired, initial) ∧
      ((∀ entry ∈ sections, entry.Returned) →
        initial.issued = (sections.map SourceSection.epochs).sum ∧
        initial.settled = (sections.map SourceSection.epochs).sum) := by
  obtain ⟨acquired, released, initial, final, locked, execution⟩ :=
    ChannelEpoch.requestChecked_has_locked_execution io catching throwing memory client request callBefore after returned executed
  obtain ⟨entered, left, initialCell, finalCell⟩ := locked
  obtain ⟨sections, state, descriptorEq, recorded, history⟩ := acquired_client_source_history io memory allocation
    exceptions client descriptor before initialized callBefore acquired created interference scope native
    (sourceScope acquired entered) entered
  obtain ⟨journal, currentCell⟩ := recorded
  have same := native.contents_unique initialCell currentCell
  subst state
  obtain ⟨awaiting, _, _, _, began, _⟩ :=
    completed_response_io_sequence io memory client request (acquired, initial) (released, final) returned completed execution
  have ready := beginning_is_ready initial awaiting began
  have extended := native.extended (entry := ⟨_, .request request, .returned returned⟩)
    journal initialCell execution finalCell left
  refine ⟨acquired, released, initial, final, sections, descriptorEq, ready,
    ⟨entered, left, journal, initialCell, extended.1⟩, execution, history, ?_⟩
  intro allReturned
  have counted := returned_client_history_counts io memory exceptions client interference
    (initialized, ProtocolState.initial) (acquired, initial) sections history (.inr ⟨rfl, rfl, rfl⟩) allReturned
  rcases counted with terminal | counted
  · simp_all
  · exact counted.2

theorem ping_source_sequence (descriptor : Fd) (state next : ControlEffects.State daemonPid)
    (bytes : ByteArray) (parsed : parseRequestBytes bytes = .ok .ping)
    (trace : List (Event (ControlEffects.Operation daemonPid)))
    (execution : Executes (ControlEffects.frame descriptor state bytes) trace (.continue next)) :
    ∃ now heartbeat sent,
      state.heartbeat.renew now = .ok heartbeat ∧ sent.val = true ∧
      next = { state with heartbeat } ∧
      trace = [⟨_, .clock, .ok now⟩, ⟨_, .send descriptor .ok, sent⟩] := by
  simp only [ControlEffects.frame, parsed, ControlEffects.request] at execution
  cases execution with
  | call execution =>
    rename_i observed
    cases observed with
    | error error => cases execution
    | ok now =>
      dsimp only at execution
      split at execution
      · cases execution
      · rename_i heartbeat renewed
        cases execution with
        | call execution =>
          rename_i sent
          dsimp only at execution
          split at execution
          · rename_i accepted
            cases execution
            exact ⟨now, heartbeat, sent, renewed, accepted, rfl, rfl⟩
          · cases execution

/-- PING follows the same framed request stream and renews its heartbeat before
the actual checked OK writer. It does not run a custody command. -/
theorem frame_run_ping (io : MonadSemantics IO world)
    (descriptor : Fd) (state next : ControlEffects.State daemonPid) (bytes : ByteArray)
    (parsed : parseRequestBytes bytes = .ok .ping) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (continued : returned.val = .continue next)
    (execution : io.execute (ControlEffects.run descriptor state bytes) before returned after) :
    ∃ now heartbeat clockAt sent,
      state.heartbeat.renew now = .ok heartbeat ∧ sent.val = true ∧
      next = { state with heartbeat } ∧
      io.execute Posix.monotonicMilliseconds before (.ok now) clockAt ∧
      io.execute ((SendEffects.program descriptor .ok).interpret SendEffects.invoke) clockAt sent after := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.frame_run_has_native_history io descriptor state bytes
    before after returned execution
  rw [continued] at followed
  obtain ⟨now, heartbeat, sent, renewed, success, nextState, exactTrace⟩ :=
    ping_source_sequence descriptor state next bytes parsed trace followed
  rw [exactTrace] at observed
  cases observed with
  | cons clock rest => cases rest with
    | cons send rest =>
      cases rest
      exact ⟨now, heartbeat, _, sent, renewed, success, nextState, clock, send⟩

def DirectResponse (descriptor : Fd) (response : Response) :
    {α : Type} → ControlEffects.Operation daemonPid α → Prop
  | _, .send actual value => actual = descriptor ∧ value = response
  | _, _ => False

/-- Direct frame replies originate only in malformed-input rejection or PING;
other commands invoke the custody interpreter with their exact parsed command. -/
theorem direct_frame_response_origin (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (invoked : InvokesWhere (DirectResponse descriptor response) (ControlEffects.frame descriptor state bytes) trace) :
    (∃ error, parseRequestBytes bytes = .error error ∧
      response = .error Errno.invalidArgument.toNat ∧ trace = []) ∨
    (parseRequestBytes bytes = .ok .ping ∧ response = .ok ∧
      ∃ now heartbeat, state.heartbeat.renew now = .ok heartbeat ∧ trace = [⟨_, .clock, .ok now⟩]) := by
  unfold ControlEffects.frame at invoked
  split at invoked
  · rename_i error parsed
    cases invoked with
    | here exact => exact .inl ⟨error, parsed, exact.2.symm, rfl⟩
    | step remaining => cases remaining
  · rename_i command parsed
    cases command <;> simp only [ControlEffects.request] at invoked
    case ping =>
      cases invoked with
      | here impossible => cases impossible
      | step remaining =>
        rename_i observed
        cases observed with
        | error error => cases remaining
        | ok now =>
          dsimp only at remaining
          split at remaining
          · cases remaining
          · rename_i heartbeat renewed
            cases remaining with
            | here exact => exact .inr ⟨parsed, exact.2.symm, now, heartbeat, renewed, rfl⟩
            | step rest => cases rest
    all_goals
      cases invoked with
      | here impossible => cases impossible
      | step rest => cases rest

/-- Endpoint identities survive descriptor duplication and process inheritance. -/
structure DuplexView (world : Type) where
  endpoint : world → Nat → Fd → Option Nat
  sent : Nat → world → List UInt8
  received : Nat → world → List UInt8
  peer : Nat → Nat

structure FreshDuplex (view : DuplexView world) (process : Nat)
    (before after : world) (guard child : Fd) where
  guardEndpoint : Nat
  childEndpoint : Nat
  distinct : guardEndpoint ≠ childEndpoint
  guardBound : view.endpoint after process guard = some guardEndpoint
  childBound : view.endpoint after process child = some childEndpoint
  guardPeer : view.peer guardEndpoint = childEndpoint
  childPeer : view.peer childEndpoint = guardEndpoint
  freshGuard : ∀ process descriptor, view.endpoint before process descriptor ≠ some guardEndpoint
  freshChild : ∀ process descriptor, view.endpoint before process descriptor ≠ some childEndpoint
  guardSent : view.sent guardEndpoint after = []
  guardReceived : view.received guardEndpoint after = []
  childSent : view.sent childEndpoint after = []
  childReceived : view.received childEndpoint after = []

/-- Fresh byte journals follow the individual socketpair call, not client allocation. -/
structure SocketPairBoundary (io : MonadSemantics IO world) (view : DuplexView world) (process : Nat) : Prop where
  created : ∀ {family socketType protocol before after guard child},
    io.execute (Native.socketPairRaw family socketType protocol) before (.ok (guard, child)) after →
      Nonempty (FreshDuplex view process before after guard child)

theorem native_socketpair_starts_empty (io : MonadSemantics IO world) (view : DuplexView world) (process : Nat)
    (native : SocketPairBoundary io view process)
    (family socketType protocol : Int32) (before after : world) (guard child : Fd)
    (created : io.execute (Native.socketPairRaw family socketType protocol) before (.ok (guard, child)) after) :
    ∃ guardEndpoint childEndpoint,
      view.endpoint after process guard = some guardEndpoint ∧ view.endpoint after process child = some childEndpoint ∧
      view.peer guardEndpoint = childEndpoint ∧ view.peer childEndpoint = guardEndpoint ∧
      view.sent guardEndpoint after = [] ∧ view.received guardEndpoint after = [] ∧
      view.sent childEndpoint after = [] ∧ view.received childEndpoint after = [] := by
  obtain ⟨fresh⟩ := native.created created
  exact ⟨fresh.guardEndpoint, fresh.childEndpoint, fresh.guardBound, fresh.childBound,
    fresh.guardPeer, fresh.childPeer, fresh.guardSent, fresh.guardReceived, fresh.childSent, fresh.childReceived⟩

end Process.SessionSource
