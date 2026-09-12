module

public import Process.ControlObservation
public import Process.RegistrySource
public import ProcessGuard.Supervisor
import all ProcessGuard.Supervisor
import all ProcessGuard.Posix
import all ProcessGuard.Signals
import all Init.System.Promise
import all Init.System.IO

public section

namespace Process.SupervisorSource

open Process.Effect ProcessGuard ProcessGuard.Posix

def inputView (state : SupervisorState) : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid :=
  ⟨state.daemonPid, state.controlFd, ⟨⟨state.heartbeat, state.registrations⟩, state.framer⟩⟩

inductive Ambient (io : MonadSemantics IO world) : world → world → Prop where
  | same : Ambient io state state
  | signal : io.execute Posix.caughtSignal before result after → Ambient io before after
  | wait : io.execute (Posix.waitPidNoHang pid) before result after → Ambient io before after
  | retire : io.execute (Posix.inspectRetireRequest path) before result after → Ambient io before after
  | leases : io.execute (Posix.inspectOperationLeases path) before result after → Ambient io before after
  | diagnostic : io.execute (tryCatch (IO.eprintln (message : String)) (fun _ => pure ())) before result after →
      Ambient io before after
  | clock : io.execute Posix.monotonicMilliseconds before result after → Ambient io before after
  | poll : io.execute (Posix.pollOne descriptor timeout) before result after → Ambient io before after
  | trans : Ambient io before middle → Ambient io middle after → Ambient io before after

private theorem consume_provenance (io : MonadSemantics IO world) (state next : SupervisorState)
    (before after : world)
    (execution : io.execute (consumeControl state) before (.consumed next) after) :
    ∃ following : ControlEffects.Receive.State state.daemonPid,
      ∃ returned : CustodyEffects.Checked (ControlEffects.Receive.program state.controlFd
        ⟨⟨state.heartbeat, state.registrations⟩, state.framer⟩),
      io.execute (ControlEffects.Receive.run state.controlFd
        ⟨⟨state.heartbeat, state.registrations⟩, state.framer⟩) before returned after ∧
      returned.val = .consumed following ∧
      inputView next = ⟨state.daemonPid, state.controlFd, following⟩ := by
  obtain ⟨readAt, returned, read, projected⟩ := io.bind_inv execution
  obtain ⟨same, unchanged⟩ := io.pure_inv projected
  cases unchanged
  split at same
  · cases same
    exact ⟨_, returned, read, by assumption, rfl⟩
  · cases same
  · cases same

private theorem reap_preserves_input (io : MonadSemantics IO world) (state next : SupervisorState)
    (before after : world) (done : Bool)
    (execution : io.execute (reapDaemon state) before (.ok (done, next)) after) : inputView next = inputView state := by
  unfold reapDaemon at execution
  split at execution
  · have same := (io.pure_inv execution).1
    cases same
    rfl
  · obtain ⟨observedAt, result, waited, returned⟩ := io.bind_inv execution
    cases result with
    | error error =>
      dsimp only at returned
      split at returned
      · have same := (io.pure_inv returned).1
        cases same
        rfl
      · cases (io.pure_inv returned).1
    | ok observed =>
      cases observed with
      | none =>
        have same := (io.pure_inv returned).1
        cases same
        rfl
      | some status =>
        have same := (io.pure_inv returned).1
        cases same
        rfl

private theorem retirement_preserves_input (io : MonadSemantics IO world) (state next : SupervisorState)
    (before after : world) (reason : Option StopReason)
    (execution : io.execute (inspectRetirement state) before (reason, next) after) : inputView next = inputView state := by
  obtain ⟨inspectedAt, request, inspected, continued⟩ := io.bind_inv execution
  dsimp only at continued
  split at continued
  · have same := (io.pure_inv continued).1
    cases same
    rfl
  · have same := (io.pure_inv continued).1
    cases same
    rfl
  · obtain ⟨leasesAt, leases, inspected, returned⟩ := io.bind_inv continued
    cases leases with
    | empty =>
      have same := (io.pure_inv returned).1
      cases same
      rfl
    | busy =>
      have same := (io.pure_inv returned).1
      cases same
      rfl
    | invalid =>
      dsimp only at returned
      split at returned
      all_goals
        obtain ⟨reportedAt, ignored, diagnostic, returned⟩ := io.bind_inv returned
        have same := (io.pure_inv returned).1
        cases same
        rfl

private theorem reap_is_ambient (io : MonadSemantics IO world) (state : SupervisorState)
    (before after : world) (result : Except Errno (Bool × SupervisorState))
    (execution : io.execute (reapDaemon state) before result after) : Ambient io before after := by
  unfold reapDaemon at execution
  split at execution
  · cases (io.pure_inv execution).2
    exact .same
  · obtain ⟨observedAt, observed, waited, returned⟩ := io.bind_inv execution
    cases observed with
    | error error =>
      dsimp only at returned
      split at returned
      all_goals
        cases (io.pure_inv returned).2
        exact .wait waited
    | ok observed =>
      cases observed
      all_goals
        cases (io.pure_inv returned).2
        exact .wait waited

private theorem retirement_is_ambient (io : MonadSemantics IO world) (state : SupervisorState)
    (before after : world) (result : Option StopReason × SupervisorState)
    (execution : io.execute (inspectRetirement state) before result after) : Ambient io before after := by
  obtain ⟨inspectedAt, request, inspected, continued⟩ := io.bind_inv execution
  dsimp only at continued
  split at continued
  · cases (io.pure_inv continued).2
    exact .retire inspected
  · cases (io.pure_inv continued).2
    exact .retire inspected
  · obtain ⟨leasesAt, leases, inspectedLeases, returned⟩ := io.bind_inv continued
    have prior : Ambient io before leasesAt := .trans (.retire inspected) (.leases inspectedLeases)
    cases leases with
    | empty => cases (io.pure_inv returned).2; exact prior
    | busy => cases (io.pure_inv returned).2; exact prior
    | invalid =>
      dsimp only at returned
      split at returned
      · obtain ⟨reportedAt, ignored, diagnostic, returned⟩ := io.bind_inv returned
        cases (io.pure_inv returned).2
        exact .trans prior (.diagnostic diagnostic)
      · obtain ⟨reportedAt, ignored, diagnostic, returned⟩ := io.bind_inv returned
        cases (io.pure_inv returned).2
        cases (io.pure_inv diagnostic).2
        exact prior

private theorem timeout_is_ambient (io : MonadSemantics IO world) (state : SupervisorState)
    (before after : world) (result : SysResult (UInt32 × Bool))
    (execution : io.execute (heartbeatPollTimeout state) before result after) : Ambient io before after := by
  unfold heartbeatPollTimeout at execution
  split at execution
  · cases (io.pure_inv execution).2
    exact .same
  all_goals
    obtain ⟨observedAt, observed, clock, returned⟩ := io.bind_inv execution
    cases observed with
    | error error => cases (io.pure_inv returned).2; exact .clock clock
    | ok now =>
      dsimp only at returned
      split at returned
      all_goals
        cases (io.pure_inv returned).2
        exact .clock clock

inductive InputRun (io : MonadSemantics IO world) :
    (Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) → world →
    (Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) → world → Prop where
  | ambient : Ambient io before after → InputRun io view before view after
  | receive {daemonPid : Pid} {state next : ControlEffects.Receive.State daemonPid}
      (returned : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state)) :
      io.execute (ControlEffects.Receive.run descriptor state) before returned after →
      returned.val = .consumed next →
      InputRun io ⟨daemonPid, descriptor, state⟩ before ⟨daemonPid, descriptor, next⟩ after
  | trans : InputRun io initial before middle middleAt → InputRun io middle middleAt final after →
      InputRun io initial before final after

private theorem consumed_input_run (io : MonadSemantics IO world) (state next : SupervisorState)
    (before after : world)
    (execution : io.execute (consumeControl state) before (.consumed next) after) :
    InputRun io (inputView state) before (inputView next) after := by
  obtain ⟨following, returned, ran, success, same⟩ := consume_provenance io state next before after execution
  rw [same]
  exact .receive returned ran success

private theorem step_input_run (io : MonadSemantics IO world) (state next : SupervisorState)
    (before after : world)
    (execution : io.execute (superviseStep state) before (.inr next) after) :
    InputRun io (inputView state) before (inputView next) after := by
  obtain ⟨signalAt, signal, caught, continued⟩ := io.bind_inv execution
  dsimp only at continued
  split at continued
  · cases (io.pure_inv continued).1
  · obtain ⟨reapedAt, reaped, reaping, continued⟩ := io.bind_inv continued
    cases reaped with
    | error error => cases (io.pure_inv continued).1
    | ok reaped =>
      rcases reaped with ⟨done, current⟩
      cases done with
      | true => cases (io.pure_inv continued).1
      | false =>
        have currentInput := reap_preserves_input io state current signalAt reapedAt false reaping
        have prior : InputRun io (inputView state) before (inputView current) reapedAt := by
          rw [currentInput]
          exact .ambient (.trans (.signal caught) (reap_is_ambient io state _ _ _ reaping))
        obtain ⟨retiredAt, retired, retiring, continued⟩ := io.bind_inv continued
        rcases retired with ⟨retirement, waiting⟩
        have waitingInput := retirement_preserves_input io current waiting reapedAt retiredAt retirement retiring
        have prior : InputRun io (inputView state) before (inputView waiting) retiredAt :=
          .trans prior (waitingInput ▸ .ambient (retirement_is_ambient io current _ _ _ retiring))
        cases retirement with
        | some reason => cases (io.pure_inv continued).1
        | none =>
          obtain ⟨timeoutAt, timed, timing, continued⟩ := io.bind_inv continued
          have prior : InputRun io (inputView state) before (inputView waiting) timeoutAt :=
            .trans prior (.ambient (timeout_is_ambient io waiting _ _ _ timing))
          cases timed with
          | error error => cases (io.pure_inv continued).1
          | ok timed =>
            rcases timed with ⟨timeout, deadline⟩
            obtain ⟨polledAt, polled, polling, continued⟩ := io.bind_inv continued
            have prior : InputRun io (inputView state) before (inputView waiting) polledAt :=
              .trans prior (.ambient (.poll polling))
            cases polled with
            | error error =>
              dsimp only at continued
              split at continued
              · obtain ⟨same, unchanged⟩ := io.pure_inv continued
                cases same
                cases unchanged
                exact prior
              · cases (io.pure_inv continued).1
            | ok events =>
              dsimp only at continued
              split at continued
              · split at continued
                · cases (io.pure_inv continued).1
                · obtain ⟨same, unchanged⟩ := io.pure_inv continued
                  cases same
                  cases unchanged
                  exact prior
              · split at continued
                · cases (io.pure_inv continued).1
                · split at continued
                  · obtain ⟨consumedAt, consumed, consuming, continued⟩ := io.bind_inv continued
                    cases consumed with
                    | fatal final => cases (io.pure_inv continued).1
                    | eof final =>
                      obtain ⟨_, observed, observedExit, continued⟩ := io.bind_inv continued
                      cases observed with
                      | error error => cases (io.pure_inv continued).1
                      | ok observed => cases observed <;> cases (io.pure_inv continued).1
                    | consumed final =>
                      dsimp only at continued
                      split at continued
                      · cases (io.pure_inv continued).1
                      · obtain ⟨same, unchanged⟩ := io.pure_inv continued
                        cases same
                        cases unchanged
                        exact .trans prior (consumed_input_run io waiting next _ _ consuming)
                  · obtain ⟨same, unchanged⟩ := io.pure_inv continued
                    cases same
                    cases unchanged
                    exact prior

inductive Iterations (io : MonadSemantics IO world) (initial : SupervisorState) (started : world) :
    SupervisorState → world → Prop where
  | initial : Iterations io initial started initial started
  | continued : Iterations io initial started state before →
      io.execute (superviseStep state) before (.inr next) after → Iterations io initial started next after

def HasInputHistory (io : MonadSemantics IO world)
    (initial final : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) (before after : world) : Prop :=
  ∃ next : ControlEffects.Receive.State initial.1,
    final = ⟨initial.1, initial.2.1, next⟩ ∧
    ChannelEpoch.InputHistory io initial.2.1 (Ambient io) initial.2.2 before next after

theorem input_run_history (io : MonadSemantics IO world)
    (initial final : Σ daemonPid, Fd × ControlEffects.Receive.State daemonPid) (before after : world)
    (ran : InputRun io initial before final after) : HasInputHistory io initial final before after := by
  induction ran with
  | ambient activity => exact ⟨_, rfl, .ambient .initial activity⟩
  | receive returned executed success => exact ⟨_, rfl, .consumed returned .initial executed success⟩
  | trans first rest ihFirst ihRest =>
    obtain ⟨middle, same, firstHistory⟩ := ihFirst
    cases same
    obtain ⟨last, same, restHistory⟩ := ihRest
    exact ⟨last, same, ChannelEpoch.InputHistory.append io _ _ _ _ _ _ _ _ firstHistory restHistory⟩

theorem iterations_input_history (io : MonadSemantics IO world)
    (initial current : SupervisorState) (before after : world)
    (iterations : Iterations io initial before current after) :
    HasInputHistory io (inputView initial) (inputView current) before after := by
  apply input_run_history
  induction iterations with
  | initial => exact .ambient .same
  | continued previous executed ih => exact .trans ih (step_input_run io _ _ _ _ executed)

def AtIteration (io : MonadSemantics IO world) (initial : SupervisorState) (started after : world) :
    {α : Type} → SuperviseOperation α → Prop
  | _, .step current => Iterations io initial started current after

private theorem prepend_step (io : MonadSemantics IO world)
    (initial next : SupervisorState) (before middle after : world) {α : Type} (operation : SuperviseOperation α)
    (first : io.execute (superviseStep initial) before (.inr next) middle)
    (rest : AtIteration io next middle after operation) : AtIteration io initial before after operation := by
  cases operation with
  | step current =>
    change Iterations io next middle current after at rest
    change Iterations io initial before current after
    induction rest with
    | initial => exact .continued .initial first
    | continued previous ran ih => exact .continued ih ran

theorem loop_invocation_has_iterations (io : MonadSemantics IO world)
    (initial : SupervisorState) (before after : world)
    (trace : List (Event SuperviseOperation)) {α : Type} (operation : SuperviseOperation α)
    (invoked : superviseMachine.Invokes initial trace operation)
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) before trace after) :
    AtIteration io initial before after operation := by
  induction invoked generalizing before after with
  | here called =>
    cases called with
    | here => cases observed; exact .initial
    | step remaining => cases remaining
  | next finished remaining ih =>
    cases finished with
    | call finished =>
      cases finished
      obtain ⟨middle, first, rest⟩ := observed.split
      cases first with
      | cons executed restFirst =>
        cases restFirst
        have subsequent := ih _ _ rest
        exact prepend_step io _ _ _ _ _ _ executed subsequent

theorem loop_invocation_has_input_history (io : MonadSemantics IO world)
    (initial current : SupervisorState) (before after : world)
    (trace : List (Event SuperviseOperation))
    (invoked : superviseMachine.Invokes initial trace (.step current))
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) before trace after) :
    HasInputHistory io (inputView initial) (inputView current) before after := by
  exact iterations_input_history io initial current before after
    (loop_invocation_has_iterations io initial before after trace (.step current) invoked observed)

variable {value : Type}

structure AmbientNative (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) : Prop where
  reference : ∀ {α} {cell : IO.Ref α} {before after result},
    io.execute cell.get before result after → observe after = observe before
  task : ∀ {α : Type} {task : Task α} {before after result},
    base.execute (IO.getTaskState task) before result after → observe after = observe before
  wait : ∀ {pid options before after result},
    io.execute (Posix.Native.waitpidRaw pid options) before result after → observe after = observe before
  lstat : ∀ {path before after result},
    io.execute (Posix.Native.lstatRaw path) before result after → observe after = observe before
  owner : ∀ {before after result},
    io.execute Posix.Native.geteuidRaw before result after → observe after = observe before
  openPath : ∀ {path flags mode before after result},
    io.execute (Posix.Native.openRaw path flags mode) before result after → observe after = observe before
  fstat : ∀ {descriptor before after result},
    io.execute (Posix.Native.fstatRaw descriptor) before result after → observe after = observe before
  close : ∀ {descriptor before after result},
    io.execute (Posix.Native.closeRaw descriptor) before result after → observe after = observe before
  directory : ∀ {descriptor before after result},
    io.execute (Posix.Native.fdopendirRaw descriptor) before result after → observe after = observe before
  readEntry : ∀ {stream before after result},
    io.execute (Posix.Native.readdirRaw stream) before result after → observe after = observe before
  closeDirectory : ∀ {stream before after result},
    io.execute (Posix.Native.closedirRaw stream) before result after → observe after = observe before
  clock : ∀ {before after result},
    io.execute IO.monoMsNow before result after → observe after = observe before
  poll : ∀ {descriptor events timeout before after result},
    io.execute (Posix.Native.pollRaw descriptor events timeout) before result after → observe after = observe before
  stderr : ∀ {before after result},
    io.execute IO.getStderr before result after → observe after = observe before
  stderr_error : ∀ {before after error},
    errors.fails IO.getStderr before error after → observe after = observe before
  write : ∀ {stream : IO.FS.Stream} {text before after result},
    io.execute (stream.putStr text) before result after → observe after = observe before
  write_error : ∀ {stream : IO.FS.Stream} {text before after error},
    errors.fails (stream.putStr text) before error after → observe after = observe before

private theorem signal_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (errors : ExceptionBoundary IO io)
    (observe : world → value) (native : AmbientNative base io errors observe)
    (before after : world) (result : UInt32)
    (execution : io.execute Posix.caughtSignal before result after) : observe after = observe before := by
  obtain ⟨readAt, installed, read, continued⟩ := io.bind_inv execution
  have first := native.reference read
  cases installed with
  | none => cases (io.pure_inv continued).2; exact first
  | some installed =>
    obtain ⟨resolvedAt, resolved, checked, continued⟩ := io.bind_inv continued
    have checked := lifted.lift_inv checked
    unfold IO.Promise.isResolved IO.hasFinished at checked
    obtain ⟨checkedAt, checkedState, task, checked⟩ := base.bind_inv checked
    cases (base.pure_inv checked).2
    have second := native.task task
    split at continued
    all_goals
      cases (io.pure_inv continued).2
      exact second.trans first

private theorem wait_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (pid : Pid) (before after : world) (result : SysResult (Option WaitStatus))
    (execution : io.execute (Posix.waitPidNoHang pid) before result after) : observe after = observe before := by
  unfold Posix.waitPidNoHang at execution
  split at execution
  · cases (io.pure_inv execution).2; rfl
  · obtain ⟨waitedAt, waited, waiting, continued⟩ := io.bind_inv execution
    have unchanged := native.wait waiting
    cases waited with
    | error error => cases (io.pure_inv continued).2; exact unchanged
    | ok waited =>
      dsimp only at continued
      split at continued
      · cases (io.pure_inv continued).2; exact unchanged
      · split at continued
        all_goals cases (io.pure_inv continued).2; exact unchanged

private theorem stat_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (path : String) (before after : world) (result : SysResult StatSnapshot)
    (execution : io.execute (Posix.lstat path) before result after) : observe after = observe before := by
  unfold Posix.lstat at execution
  split at execution
  · cases (io.pure_inv execution).2; rfl
  · obtain ⟨readAt, read, reading, continued⟩ := io.bind_inv execution
    cases read
    all_goals cases (io.pure_inv continued).2; exact native.lstat reading

private theorem retire_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (path : Option String) (before after : world) (result : RetireRequestState)
    (execution : io.execute (Posix.inspectRetireRequest path) before result after) : observe after = observe before := by
  cases path with
  | none => cases (io.pure_inv execution).2; rfl
  | some path =>
    obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv execution
    have first := stat_preserves base io errors observe native path _ _ _ stating
    cases stated with
    | error error =>
      dsimp only at continued
      split at continued
      all_goals cases (io.pure_inv continued).2; exact first
    | ok stat =>
      obtain ⟨ownerAt, owner, readOwner, continued⟩ := io.bind_inv continued
      have second := native.owner readOwner
      split at continued
      all_goals cases (io.pure_inv continued).2; exact second.trans first

private theorem open_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (path : String) (flags : Int32) (mode : UInt32) (before after : world) (result : SysResult Fd)
    (execution : io.execute (Posix.openPath path flags mode) before result after) : observe after = observe before := by
  unfold Posix.openPath at execution
  split at execution
  · cases (io.pure_inv execution).2; rfl
  · exact native.openPath execution

private theorem fstat_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (descriptor : Fd) (before after : world) (result : SysResult StatSnapshot)
    (execution : io.execute (Posix.fstat descriptor) before result after) : observe after = observe before := by
  obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv execution
  cases stated
  all_goals cases (io.pure_inv continued).2; exact native.fstat stating

private theorem close_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (descriptor : Fd) (before after : world) (result : Unit)
    (execution : io.execute (Posix.closeIgnoringErrors descriptor) before result after) : observe after = observe before := by
  obtain ⟨closedAt, closed, closing, continued⟩ := io.bind_inv execution
  cases (io.pure_inv continued).2
  exact native.close closing

private theorem lease_contents_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (errors : ExceptionBoundary IO io)
    (observe : world → value) (native : AmbientNative base io errors observe)
    (stream : NativeHandle) (before after : world) (result : OperationLeaseState)
    (execution : io.execute (Posix.operationLeaseContents stream) before result after) : observe after = observe before := by
  obtain ⟨readAt, returned, read, projected⟩ := io.bind_inv execution
  cases (io.pure_inv projected).2
  have leaf : ∀ {α} {operation : LeaseDirectoryEffects.Operation α} {before after result},
      io.execute (LeaseDirectoryEffects.invoke operation) before result after → observe after = observe before := by
    intro α operation before after result executed
    cases operation with
    | read stream => exact native.readEntry executed
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => observe after = observe before)
    (LeaseDirectoryEffects.machine stream) LeaseDirectoryEffects.invoke leaf () before after returned read
  exact observes_preserves _ (fun state => observe state = observe before)
    (fun previous step => step.trans previous) rfl observed

private theorem leases_preserve (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (errors : ExceptionBoundary IO io)
    (observe : world → value) (native : AmbientNative base io errors observe)
    (path : String) (before after : world) (result : OperationLeaseState)
    (execution : io.execute (Posix.inspectOperationLeases path) before result after) : observe after = observe before := by
  obtain ⟨openedAt, opened, opening, continued⟩ := io.bind_inv execution
  have first := open_preserves base io errors observe native path _ _ _ _ _ opening
  cases opened with
  | error error => cases (io.pure_inv continued).2; exact first
  | ok descriptor =>
    obtain ⟨statedAt, stated, stating, continued⟩ := io.bind_inv continued
    have prior := (fstat_preserves base io errors observe native descriptor _ _ _ stating).trans first
    cases stated with
    | error error =>
      obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
      cases (io.pure_inv returned).2
      exact (close_preserves base io errors observe native descriptor _ _ _ closing).trans prior
    | ok stat =>
      obtain ⟨ownerAt, owner, reading, continued⟩ := io.bind_inv continued
      have prior := (native.owner reading).trans prior
      split at continued
      · obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
        cases (io.pure_inv returned).2
        exact (close_preserves base io errors observe native descriptor _ _ _ closing).trans prior
      · obtain ⟨directoryAt, directory, creating, continued⟩ := io.bind_inv continued
        have prior := (native.directory creating).trans prior
        cases directory with
        | error error =>
          obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
          cases (io.pure_inv returned).2
          exact (close_preserves base io errors observe native descriptor _ _ _ closing).trans prior
        | ok stream =>
          obtain ⟨readAt, read, reading, continued⟩ := io.bind_inv continued
          have prior := (lease_contents_preserves base io runtime errors observe native stream _ _ _ reading).trans prior
          obtain ⟨closedAt, closed, closing, returned⟩ := io.bind_inv continued
          have prior := (native.closeDirectory closing).trans prior
          cases closed
          all_goals cases (io.pure_inv returned).2; exact prior

private theorem clock_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (before after : world) (result : SysResult UInt64)
    (execution : io.execute Posix.monotonicMilliseconds before result after) : observe after = observe before := by
  obtain ⟨clockAt, clock, reading, continued⟩ := io.bind_inv execution
  have prior := native.clock reading
  split at continued
  all_goals cases (io.pure_inv continued).2; exact prior

private theorem poll_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (descriptor : Fd) (timeout : UInt32) (before after : world) (result : SysResult PollResult)
    (execution : io.execute (Posix.pollOne descriptor timeout) before result after) : observe after = observe before := by
  unfold Posix.pollOne at execution
  split at execution
  · cases (io.pure_inv execution).2; rfl
  · obtain ⟨polledAt, polled, polling, continued⟩ := io.bind_inv execution
    cases polled
    all_goals cases (io.pure_inv continued).2; exact native.poll polling

private theorem diagnostic_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (message : String) (before after : world) (result : Unit)
    (execution : io.execute (tryCatch (IO.eprintln message) (fun _ => pure ())) before result after) :
    observe after = observe before := by
  rcases errors.catch_inv execution with original | ⟨failedAt, error, failed, handled⟩
  · unfold IO.eprintln IO.eprint at original
    obtain ⟨streamAt, stream, getting, writing⟩ := io.bind_inv original
    exact (native.write writing).trans (native.stderr getting)
  · cases (io.pure_inv handled).2
    unfold IO.eprintln IO.eprint at failed
    rcases errors.bind_inv failed with getting | ⟨streamAt, stream, getting, writing⟩
    · exact native.stderr_error getting
    · exact (native.write_error writing).trans (native.stderr getting)

theorem ambient_preserves (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (observe : world → value) (native : AmbientNative base io errors observe)
    (before after : world) (activity : Ambient io before after) : observe after = observe before := by
  induction activity with
  | same => rfl
  | signal ran => exact signal_preserves base io lifted errors observe native _ _ _ ran
  | wait ran => exact wait_preserves base io errors observe native _ _ _ _ ran
  | retire ran => exact retire_preserves base io errors observe native _ _ _ _ ran
  | leases ran => exact leases_preserve base io runtime errors observe native _ _ _ _ ran
  | diagnostic ran => exact diagnostic_preserves base io errors observe native _ _ _ _ ran
  | clock ran => exact clock_preserves base io errors observe native _ _ _ ran
  | poll ran => exact poll_preserves base io errors observe native _ _ _ _ _ ran
  | trans first rest ihFirst ihRest => exact ihRest.trans ihFirst

theorem loop_invocation_has_input_bytes (base : MonadSemantics BaseIO world) (io : MonadSemantics IO world)
    (lifted : BaseLiftBoundary base io) (runtime : Machine.LoopBoundary io)
    (errors : ExceptionBoundary IO io) (journal : Fd → world → List UInt8)
    (initial current : SupervisorState) (before after : world)
    (reads : ControlObservation.ReadJournalBoundary io journal)
    (native : ControlObservation.Native io (journal initial.controlFd))
    (ambient : AmbientNative base io errors (journal initial.controlFd))
    (trace : List (Event SuperviseOperation))
    (invoked : superviseMachine.Invokes initial trace (.step current))
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) before trace after) :
    ∃ next : ControlEffects.Receive.State initial.daemonPid,
      ∃ bytes : ByteArray, ∃ completed : Array ByteArray,
      inputView current = ⟨initial.daemonPid, initial.controlFd, next⟩ ∧
      Framer.Delivered initial.framer bytes next.framer completed ∧
      journal initial.controlFd after = journal initial.controlFd before ++ bytes.toList := by
  obtain ⟨next, same, history⟩ := loop_invocation_has_input_history io initial current before after trace invoked observed
  obtain ⟨bytes, completed, delivered, read⟩ := ControlObservation.input_history_bytes io runtime journal
    initial.controlFd reads native (Ambient io)
    (fun first last activity => ambient_preserves base io lifted runtime errors _ ambient first last activity)
    _ next before after history
  exact ⟨next, bytes, completed, same, delivered, read⟩

theorem loop_invocation_retains_registration (io : MonadSemantics IO world)
    (initial current : SupervisorState) (before after : world)
    (trace : List (Event SuperviseOperation))
    (invoked : superviseMachine.Invokes initial trace (.step current))
    (observed : Observes (fun {α} first (operation : SuperviseOperation α) result last =>
      io.execute (superviseInvoke operation) first result last) before trace after)
    (token : RegistrationToken) (original retained : BoundProcessGroup)
    (registered : initial.registrations.findToken? token = some original)
    (present : current.registrations.findToken? token = some retained) :
    RegistrySource.SameIdentity original retained := by
  obtain ⟨next, same, history⟩ := loop_invocation_has_input_history io initial current before after trace invoked observed
  have forward := RegistrySource.input_history_advances_inventory io initial.controlFd (Ambient io)
    _ next before after history
  have presentNext : next.control.registrations.findToken? token = some retained := by
    have selected := congrArg (fun view : Σ pid, Fd × ControlEffects.Receive.State pid =>
      view.2.2.control.registrations.findToken? token) same
    dsimp only [inputView] at selected
    exact selected.symm.trans present
  exact forward.retains_token_identity _ _ token original retained registered presentNext

end Process.SupervisorSource
