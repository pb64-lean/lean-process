module

public import Process.SessionSource
import all Process.Effect
import all Process.SessionSource
import all Process.Guard.Client

public section

namespace Process.SessionTerminal

open Process.Effect Process.SourceHistory Process.SessionSource
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

private theorem nonready_source_all (descriptor : Fd) (state : ProtocolState) (request : Request)
    (nonready : state.phase ≠ .ready) (predicate : ∀ {α}, RequestEffects.Operation α → Prop) :
    (RequestEffects.program descriptor state request).All predicate := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase with
  | ready => exact False.elim (nonready rfl)
  | awaiting =>
    unfold RequestEffects.program
    split <;> trivial
  | terminal =>
    unfold RequestEffects.program
    split <;> trivial

theorem nonready_request_prefix_unchanged (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (nonready : before.2.phase ≠ .ready)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (client := client) (.request request)) before after) :
    after = before := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · exact partialMemory.get_inv reading
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    have noCalls := Program.interpret_frames memory.atomic partialMemory.atomic Eq
      (fun _ => rfl) (fun _ _ _ first second => first.trans second) RequestEffects.invoke
      (RequestEffects.program client.descriptor before.2 request)
      (nonready_source_all client.descriptor before.2 request nonready _)
    rcases partialMemory.atomic.bind_inv continued with running | ⟨doneAt, checked, ran, projected⟩
    · exact (noCalls _ _ running).symm
    · have same := noCalls _ _ (partialMemory.atomic.returned ran)
      exact (partialMemory.atomic.pure_inv projected).trans same.symm

private theorem fail_not_ready (state : ProtocolState) : state.fail.phase ≠ .ready := by
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp [ProtocolState.fail]

private theorem set_fail_not_ready (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (before after : world × ProtocolState) (nonready : before.2.phase ≠ .ready)
    (progressed : partialMemory.atomic.progress (set before.2.fail) before after) : after.2.phase ≠ .ready := by
  rcases partialMemory.set_value progressed with unchanged | written
  · simpa only [unchanged] using nonready
  · simpa only [written] using fail_not_ready before.2

theorem nonready_cleanup_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (before after : world × ProtocolState) (nonready : before.2.phase ≠ .ready)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (.exceptionCleanup (client := client))) before after) :
    after.2.phase ≠ .ready := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · simpa only [partialMemory.get_inv reading] using nonready
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    rcases partialMemory.atomic.bind_inv continued with setting | ⟨setAt, ignored, written, continued⟩
    · exact set_fail_not_ready io partialIO memory partialMemory before after nonready setting
    · have value := memory.set_inv written
      subst setAt
      rcases partialMemory.atomic.bind_inv continued with closing | ⟨closedAt, closed, ran, projected⟩
      · simpa only [partialMemory.lift_value closing] using fail_not_ready before.2
      · have cell := (memory.lift_inv ran).1
        simpa only [partialMemory.atomic.pure_inv projected, cell] using fail_not_ready before.2

theorem nonready_close_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (before after : world × ProtocolState) (nonready : before.2.phase ≠ .ready)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (.close (client := client))) before after) :
    after.2.phase ≠ .ready := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · simpa only [partialMemory.get_inv reading] using nonready
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    split at continued
    · simpa only [partialMemory.atomic.pure_inv continued] using nonready
    · rcases partialMemory.atomic.bind_inv continued with setting | ⟨setAt, ignored, written, continued⟩
      · exact set_fail_not_ready io partialIO memory partialMemory before after nonready setting
      · have value := memory.set_inv written
        subst setAt
        rcases partialMemory.atomic.bind_inv continued with closing | ⟨closedAt, closed, ran, projected⟩
        · simpa only [partialMemory.lift_value closing, ProtocolState.close] using fail_not_ready before.2
        · have cell := (memory.lift_inv ran).1
          cases closed with
          | error error =>
            simpa only [partialMemory.atomic.pure_inv projected, cell, ProtocolState.close] using fail_not_ready before.2
          | ok value =>
            cases value
            simpa only [partialMemory.atomic.pure_inv projected, cell, ProtocolState.close] using fail_not_ready before.2

theorem nonready_operation_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (operation : ClientOperation client α)
    (before after : world × ProtocolState) (nonready : before.2.phase ≠ .ready)
    (progressed : partialMemory.atomic.progress operation.invoke before after) : after.2.phase ≠ .ready := by
  cases operation with
  | request request =>
    have same := nonready_request_prefix_unchanged io partialIO memory partialMemory client request before after nonready progressed
    simpa only [same] using nonready
  | snapshot => simpa only [partialMemory.get_inv progressed] using nonready
  | close => exact nonready_close_prefix io partialIO memory partialMemory client before after nonready progressed
  | exceptionCleanup => exact nonready_cleanup_prefix io partialIO memory partialMemory client before after nonready progressed

/-- An exited ambiguous request cannot be retried through a later caller.
Failed and still-active later actions are included in this source history. -/
theorem nonready_source_history (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (interference : world → world → Prop) (before after : world × ProtocolState)
    (nonready : before.2.phase ≠ .ready)
    (history : SourceExecution memory.atomic exceptions partialMemory.atomic
      (fun {α} (operation : ClientOperation client α) => operation.invoke) interference before after) :
    after.2.phase ≠ .ready := by
  apply history.preserves memory.atomic exceptions partialMemory.atomic ClientOperation.invoke interference
    (fun _ state => state.phase ≠ .ready) _ _ _ _ before after nonready
  · intro α operation before after returned initial executed
    exact nonready_operation_prefix io partialIO memory partialMemory client operation before after initial
      (partialMemory.atomic.returned executed)
  · intro α operation before after error initial failed
    exact nonready_operation_prefix io partialIO memory partialMemory client operation before after initial
      (failures.failed failed)
  · intro α operation before after initial progressed
    exact nonready_operation_prefix io partialIO memory partialMemory client operation before after initial progressed
  · intro before after state initial changed
    exact initial

theorem nonready_history_cannot_complete (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (interference : world → world → Prop)
    (before acquired after : world × ProtocolState) (nonready : before.2.phase ≠ .ready)
    (history : SourceExecution memory.atomic exceptions partialMemory.atomic
      (fun {α} (operation : ClientOperation client α) => operation.invoke) interference before acquired)
    (request : Request) (returned : CheckedRequest client request)
    (executed : client.ExecutesRequestBody request memory.atomic acquired returned after) :
    ¬ CompletedResponse request returned.val := by
  intro completed
  have nonready := nonready_source_history io partialIO memory partialMemory exceptions failures client interference
    before acquired nonready history
  obtain ⟨awaiting, _, _, _, began, _⟩ :=
    completed_response_io_sequence io memory client request acquired after returned completed executed
  rcases acquired with ⟨native, state⟩
  rcases state with ⟨phase, issued, settled, accounting⟩
  cases phase <;> simp_all [ProtocolState.beginRequest]

def ChannelCall : {α : Type} → RequestEffects.Operation α → Prop
  | _, .write .. | _, .read .. => True
  | _, .publish .. | _, .close .. => False

private theorem failure_has_no_channel (descriptor : Fd) (state : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) :
    ¬ InvokesWhere ChannelCall (RequestEffects.fail descriptor state error) trace := by
  apply Program.not_invokesWhere ChannelCall
  simp [RequestEffects.fail, Program.All, ChannelCall]

/-- Every request-channel read or write is preceded by the actual awaiting
publication; no later branch of that transaction performs another channel IO. -/
theorem channel_invocation_is_awaiting (io : MonadSemantics IO world)
    (descriptor : Fd) (request : Request) (before calledAt : world × ProtocolState)
    (trace : List (Event RequestEffects.Operation))
    (invoked : InvokesWhere ChannelCall (RequestEffects.program descriptor before.2 request) trace)
    (observed : Observes (ChannelEpoch.ClientStep io) before trace calledAt) :
    calledAt.2.phase = .awaiting := by
  unfold RequestEffects.program at invoked
  split at invoked
  · cases invoked
  · unfold RequestEffects.transaction at invoked
    split at invoked
    · cases invoked
    · rename_i awaiting began
      have awaitingPhase := (ProtocolState.begin_issues_exactly_one _ _ began).1
      cases invoked with
      | here impossible => cases impossible
      | step afterPublish =>
        cases observed with
        | cons published observed =>
          change _ = (before.1, awaiting) at published
          subst published
          cases afterPublish with
          | here channel => cases observed; exact awaitingPhase
          | step afterWrite =>
            rename_i written
            cases observed with
            | cons write observed =>
              obtain ⟨sameCell, writtenIO⟩ := write
              cases written with
              | error error => exact False.elim (failure_has_no_channel _ _ _ _ afterWrite)
              | ok value =>
                cases value
                cases afterWrite with
                | here channel =>
                  cases observed
                  simpa only [sameCell] using awaitingPhase
                | step afterRead =>
                  dsimp only at afterRead
                  split at afterRead
                  · exact False.elim (failure_has_no_channel _ _ _ _ afterRead)
                  · split at afterRead
                    · cases afterRead with
                      | here impossible => cases impossible
                      | step done => cases done
                    · cases afterRead with
                      | here impossible => cases impossible
                      | step done => cases done
                    · exact False.elim (failure_has_no_channel _ _ _ _ afterRead)

def OperationFailed {atomic : MonadSemantics (Std.AtomicT ProtocolState IO) (world × ProtocolState)}
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) atomic)
    (operation : RequestEffects.Operation α) (before : world × ProtocolState) (error : IO.Error)
    (after : world × ProtocolState) : Prop :=
  exceptions.fails (RequestEffects.invoke operation) before error after

structure RequestFault (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (client : Client) (request : Request) (before after : world × ProtocolState) (error : IO.Error) where
  Result : Type
  operation : RequestEffects.Operation Result
  trace : List (Event RequestEffects.Operation)
  calledAt : world × ProtocolState
  invoked : Invokes (RequestEffects.program client.descriptor before.2 request) trace operation
  observed : Observes (ChannelEpoch.ClientStep io) before trace calledAt
  failed : OperationFailed exceptions operation calledAt error after

theorem failed_request_has_source_fault (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (request : Request) (before after : world × ProtocolState) (error : IO.Error)
    (failed : exceptions.fails (ClientOperation.invoke (client := client) (.request request)) before error after) :
    after = before ∨ Nonempty (RequestFault io memory exceptions client request before after error) := by
  rcases exceptions.bind_inv failed with reading | ⟨readAt, current, read, continued⟩
  · exact .inl (partialMemory.get_inv (failures.failed reading))
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    rcases exceptions.bind_inv continued with interpreting | ⟨doneAt, checked, ran, projected⟩
    · obtain ⟨α, operation, trace, calledAt, invoked, observed, failed⟩ :=
        Program.interpret_exception memory.atomic exceptions (ChannelEpoch.ClientStep io) RequestEffects.invoke
          (ChannelEpoch.client_invoke_refines io memory) (RequestEffects.program client.descriptor before.2 request)
          before after error interpreting
      exact .inr ⟨⟨α, operation, trace, calledAt, invoked, observed, failed⟩⟩
    · exact False.elim (exceptions.pure_never projected)

private theorem invokesWhere_of_invokes {Op : Type → Type} {α β : Type} {program : Program Op α}
    {operation : Op β} {trace : List (Event Op)}
    (predicate : ∀ {γ}, Op γ → Prop) (selected : predicate operation) (invoked : Invokes program trace operation) :
    InvokesWhere predicate program trace := by
  induction invoked with
  | here => exact .here selected
  | step invoked ih => exact .step (ih selected)

theorem failed_channel_call_retains_awaiting (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (request : Request) (before after : world × ProtocolState) (error : IO.Error)
    (fault : RequestFault io memory exceptions client request before after error)
    (channel : ChannelCall fault.operation) : after.2.phase = .awaiting := by
  have selected := invokesWhere_of_invokes
    (program := RequestEffects.program client.descriptor before.2 request) ChannelCall channel fault.invoked
  have awaiting := channel_invocation_is_awaiting io client.descriptor request before fault.calledAt fault.trace selected fault.observed
  have prefixFailed := failures.failed fault.failed
  rcases fault with ⟨result, operation, trace, calledAt, invoked, observed, failed⟩
  cases operation with
  | publish state => cases channel
  | close descriptor => cases channel
  | write descriptor bytes => simpa only [partialMemory.lift_value prefixFailed] using awaiting
  | read descriptor => simpa only [partialMemory.lift_value prefixFailed] using awaiting

end Process.SessionTerminal
