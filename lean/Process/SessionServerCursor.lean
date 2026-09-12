module

public import Process.SupervisorSource
public import Process.SessionResidual
public import Process.SourceEntry
import all Process.SourceEntry
import all Process.FrameResponseSource
import all ProcessGuard.Supervisor
import all Process.SupervisorSource
import all Process.SessionScript

public section

noncomputable section

namespace Process.SessionServerCursor

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SupervisorSource

private def Consumption : Type := ConsumeResult

private inductive Operation : Type → Type where
  | signal : Operation UInt32
  | reap (state : SupervisorState) : Operation (Except Errno (Bool × SupervisorState))
  | retirement (state : SupervisorState) : Operation (Option StopReason × SupervisorState)
  | timeout (state : SupervisorState) : Operation (SysResult (UInt32 × Bool))
  | poll (descriptor : Fd) (timeout : UInt32) : Operation (SysResult PollResult)
  | consume (state : SupervisorState) : Operation Consumption
  | eof (state : SupervisorState) : Operation (Except Errno (Option SupervisorState))

private def invoke : Operation α → IO α
  | .signal => Posix.caughtSignal
  | .reap state => reapDaemon state
  | .retirement state => inspectRetirement state
  | .timeout state => heartbeatPollTimeout state
  | .poll descriptor timeout => Posix.pollOne descriptor timeout
  | .consume state => consumeControl state
  | .eof state => daemonExitAfterEof 5 state

def consumeState (state : SupervisorState) (next : ControlEffects.Receive.State state.daemonPid) : SupervisorState :=
  { state with heartbeat := next.control.heartbeat, registrations := next.control.registrations, framer := next.framer }

private def program (state : SupervisorState) : Program Operation (Sum Stop SupervisorState) :=
  .call .signal fun signal =>
  if signal != 0 then .done (.inl ⟨.signal signal, state⟩)
  else .call (.reap state) fun reaped =>
    match reaped with
    | .error _ => .done (.inl ⟨.internalError, state⟩)
    | .ok (true, state) => .done (.inl ⟨.daemonExit, state⟩)
    | .ok (false, state) =>
      .call (.retirement state) fun (retirement, state) =>
      match retirement with
      | some reason => .done (.inl ⟨reason, state⟩)
      | none => .call (.timeout state) fun timed =>
        match timed with
        | .error _ => .done (.inl ⟨.internalError, state⟩)
        | .ok (pollTimeout, deadlineReached) =>
          let deadlineBeforePoll := state.heartbeat.deadlineMs
          .call (.poll state.controlFd pollTimeout) fun polled =>
          match polled with
          | .error error =>
            if error == Errno.interrupted then .done (.inr state)
            else .done (.inl ⟨.internalError, state⟩)
          | .ok events =>
            if !events.readable && !events.hangup && !events.error && !events.invalid then
              if deadlineReached then .done (.inl ⟨.heartbeatTimeout, state⟩) else .done (.inr state)
            else if events.error || events.invalid then .done (.inl ⟨.protocolError, state⟩)
            else if events.readable || events.hangup then
              .call (.consume state) fun returned =>
              match returned with
              | ConsumeResult.fatal state => .done (.inl ⟨.protocolError, state⟩)
              | ConsumeResult.eof state =>
                .call (.eof state) fun observed =>
                match observed with
                | .error _ => .done (.inl ⟨.internalError, state⟩)
                | .ok (some state) => .done (.inl ⟨.daemonExit, state⟩)
                | .ok none => .done (.inl ⟨.controlEof, state⟩)
              | ConsumeResult.consumed state =>
                if deadlineReached && state.heartbeat.deadlineMs == deadlineBeforePoll then
                  .done (.inl ⟨.heartbeatTimeout, state⟩)
                else .done (.inr state)
            else .done (.inr state)

private def interpret : Program Operation α → IO α
  | .done value => pure value
  | .call operation next => invoke operation >>= fun returned => interpret (next returned)

def SourceStep (state : SupervisorState) : IO (Sum Stop SupervisorState) := interpret (program state)

theorem source_is_supervise_step (state : SupervisorState) : SourceStep state = superviseStep state := by
  simp only [SourceStep, program, interpret, invoke, superviseStep, consumeControl]
  congr 1
  funext signal
  split <;> try rfl
  simp only [interpret, invoke]
  congr 1
  funext reaped
  cases reaped with
  | error error => rfl
  | ok reaped =>
    rcases reaped with ⟨done, state⟩
    cases done <;> try rfl
    simp only [interpret, invoke]
    congr 1
    funext retired
    rcases retired with ⟨retirement, state⟩
    cases retirement <;> try rfl
    simp only [interpret, invoke]
    congr 1
    funext timed
    cases timed with
    | error error => rfl
    | ok timed =>
      rcases timed with ⟨timeout, deadline⟩
      simp only [interpret, invoke]
      congr 1
      funext polled
      cases polled with
      | error error =>
        dsimp only
        split <;> rfl
      | ok events =>
        dsimp only
        split
        · split <;> rfl
        · split
          · rfl
          · split
            · simp only [interpret, invoke, consumeControl]
              congr 1
              funext returned
              cases returned with
              | fatal next => rfl
              | consumed next =>
                dsimp only
                split <;> rfl
              | eof next =>
                simp only [interpret, invoke]
                congr 1
                funext observed
                cases observed with
                | error error => rfl
                | ok observed => cases observed <;> rfl
            · rfl


private def Consumes (target : SupervisorState) : Operation α → Prop
  | .consume current => current = target
  | _ => False

def ConsumeInvocation (io : MonadSemantics IO world) (state current : SupervisorState)
    (before calledAt : world) : Prop :=
  ∃ trace, InvokesWhere (Consumes current) (program state) trace ∧
    Observes (fun {α} first (operation : Operation α) result last =>
      io.execute (invoke operation) first result last) before trace calledAt

private theorem consume_invocation_trace (state current : SupervisorState)
    (trace : List (Event Operation)) (invoked : InvokesWhere (Consumes current) (program state) trace) :
    ∃ (signal : UInt32) (reaped : SupervisorState) (timeout : UInt32) (deadline : Bool) (events : PollResult),
      trace = [⟨UInt32, .signal, signal⟩, ⟨_, .reap state, .ok (false, reaped)⟩,
        ⟨_, .retirement reaped, (none, current)⟩, ⟨_, .timeout current, .ok (timeout, deadline)⟩,
        ⟨_, .poll current.controlFd timeout, .ok events⟩] := by
  unfold program at invoked
  cases invoked with
  | here impossible => cases impossible
  | step invoked =>
    rename_i tail signal
    dsimp only at invoked
    split at invoked
    · cases invoked
    · cases invoked with
      | here impossible => cases impossible
      | step invoked =>
        rename_i tail observed
        cases observed with
        | error error => cases invoked
        | ok observed =>
          rcases observed with ⟨done, reaped⟩
          cases done with
          | true => cases invoked
          | false =>
            cases invoked with
            | here impossible => cases impossible
            | step invoked =>
              rename_i tail retired
              rcases retired with ⟨retirement, waiting⟩
              cases retirement with
              | some reason => cases invoked
              | none =>
                cases invoked with
                | here impossible => cases impossible
                | step invoked =>
                  rename_i tail timed
                  cases timed with
                  | error error => cases invoked
                  | ok timed =>
                    rcases timed with ⟨timeout, deadline⟩
                    cases invoked with
                    | here impossible => cases impossible
                    | step invoked =>
                      rename_i tail polled
                      dsimp only at invoked
                      cases polled with
                      | error error =>
                        dsimp only at invoked
                        split at invoked <;> cases invoked
                      | ok events =>
                        dsimp only at invoked
                        split at invoked
                        · split at invoked <;> cases invoked
                        · split at invoked
                          · cases invoked
                          · split at invoked
                            · cases invoked with
                              | here same =>
                                dsimp only [Consumes] at same
                                subst waiting
                                exact ⟨signal, reaped, timeout, deadline, events, rfl⟩
                              | step remaining =>
                                rename_i tail consumed
                                cases consumed with
                                | fatal next => cases remaining
                                | consumed next =>
                                  dsimp only at remaining
                                  split at remaining <;> cases remaining
                                | eof next =>
                                  cases remaining with
                                  | here impossible => cases impossible
                                  | step remaining =>
                                    rename_i tail exited
                                    cases exited with
                                    | error error => cases remaining
                                    | ok exited => cases exited <;> cases remaining
                            · cases invoked

theorem consume_invocation_preserves_input (io : MonadSemantics IO world)
    (state current : SupervisorState) (before calledAt : world)
    (invoked : ConsumeInvocation io state current before calledAt) :
    inputView current = inputView state ∧ Ambient io before calledAt := by
  obtain ⟨trace, selected, observed⟩ := invoked
  obtain ⟨signal, reaped, timeout, deadline, events, rfl⟩ := consume_invocation_trace state current trace selected
  cases observed with
  | cons caught observed =>
    cases observed with
    | cons reaping observed =>
      cases observed with
      | cons retirement observed =>
        cases observed with
        | cons timing observed =>
          cases observed with
          | cons polling observed =>
            cases observed
            have first := reap_preserves_input io state reaped _ _ false reaping
            have second := retirement_preserves_input io reaped current _ _ none retirement
            exact ⟨second.trans first, .trans (.signal caught) (.trans (reap_is_ambient io state _ _ _ reaping)
              (.trans (retirement_is_ambient io reaped _ _ _ retirement)
                (.trans (timeout_is_ambient io current _ _ _ timing) (.poll polling))))⟩


theorem loop_receive_has_input_history (io : MonadSemantics IO world)
    (initial iteration current : SupervisorState) (started iterationAt calledAt : world)
    (trace : List (Event SuperviseOperation))
    (invoked : superviseMachine.Invokes initial trace (.step iteration))
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) started trace iterationAt)
    (receiving : ConsumeInvocation io iteration current iterationAt calledAt) :
    HasInputHistory io (inputView initial) (inputView current) started calledAt := by
  obtain ⟨next, same, history⟩ := loop_invocation_has_input_history io initial iteration started iterationAt trace invoked observed
  obtain ⟨unchanged, ambient⟩ := consume_invocation_preserves_input io iteration current iterationAt calledAt receiving
  exact ⟨next, unchanged.trans same, .ambient history ambient⟩

theorem consume_prefix_preserves_bytes (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (view : Process.SessionSource.DuplexView world)
    (clientEndpoint serverEndpoint : Nat)
    (native : AmbientNative base io errors (Process.SessionDuplex.Journals.observe view clientEndpoint serverEndpoint))
    (state current : SupervisorState) (before calledAt : world)
    (invoked : ConsumeInvocation io state current before calledAt) :
    Process.SessionDuplex.Journals.observe view clientEndpoint serverEndpoint calledAt =
      Process.SessionDuplex.Journals.observe view clientEndpoint serverEndpoint before := by
  exact ambient_preserves base io lifted runtime errors _ native before calledAt
    (consume_invocation_preserves_input io state current before calledAt invoked).2

/-- The receiver's activation starts at the first effect of consumeControl. -/
def ConsumeProgresses (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (state : SupervisorState) (before after : world) : Prop :=
  partialIO.progress (consumeControl state) before after

theorem consume_prefix_has_receiver (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (state : SupervisorState) (before after : world)
    (progressed : ConsumeProgresses io partialIO state before after) :
    partialIO.progress (ControlEffects.Receive.run state.controlFd
      ⟨⟨state.heartbeat, state.registrations⟩, state.framer⟩) before after := by
  rcases partialIO.bind_inv progressed with receiving | ⟨receivedAt, returned, received, finishing⟩
  · exact receiving
  · have same := partialIO.pure_inv finishing
    subst after
    exact partialIO.returned received


private theorem interpreter_is_generic (source : Program Operation α) :
    interpret source = SourceEntry.interpret invoke source := by
  induction source with
  | done value => rfl
  | call operation next ih =>
    simp only [interpret, SourceEntry.interpret]
    congr 1
    funext returned
    exact ih returned

def NativeEntries (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io) : Type 1 :=
  SourceEntry.Boundary io partialIO Operation invoke

def CallsConsume (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (native : NativeEntries io partialIO) (state current : SupervisorState) (before calledAt : world) : Prop :=
  native.calls (superviseStep state) (.consume current) before calledAt

theorem called_consume_has_source_invocation (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (native : NativeEntries io partialIO)
    (state current : SupervisorState) (before calledAt : world)
    (called : CallsConsume io partialIO native state current before calledAt) :
    ConsumeInvocation io state current before calledAt := by
  change native.calls (superviseStep state) (.consume current) before calledAt at called
  rw [← source_is_supervise_step, SourceStep, interpreter_is_generic] at called
  obtain ⟨trace, selected, observed⟩ := SourceEntry.entry_has_source_invocation io partialIO invoke native
    (program state) (.consume current) before calledAt called
  exact ⟨trace, FrameResponseSource.invokes_where (Consumes current) _ _ _ selected rfl, observed⟩

theorem called_receive_has_input_history (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (native : NativeEntries io partialIO)
    (initial iteration current : SupervisorState) (started iterationAt calledAt : world)
    (trace : List (Event SuperviseOperation))
    (invoked : superviseMachine.Invokes initial trace (.step iteration))
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) started trace iterationAt)
    (called : CallsConsume io partialIO native iteration current iterationAt calledAt) :
    HasInputHistory io (inputView initial) (inputView current) started calledAt :=
  loop_receive_has_input_history io initial iteration current started iterationAt calledAt trace invoked observed
    (called_consume_has_source_invocation io partialIO native iteration current iterationAt calledAt called)

end Process.SessionServerCursor

end
