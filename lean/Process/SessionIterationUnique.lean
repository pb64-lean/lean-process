module

public import Process.SessionServerStack
public import Process.InvocationTreeSource
public import Process.SessionResponseOrigin
public import Process.InvocationLoopSource
public import Process.SessionTreeOrigins
public import Process.SessionResponsePayload
import all Process.SessionServerStack
import all Process.SessionServerCursor
import all Process.SupervisorSource
import all Process.SessionScript
import all Process.InvocationTreeSource
import all ProcessGuard.Supervisor
import all Process.SessionOrigins
import all Process.SessionEpochStart
import all Process.SessionReadBounds
import all ProcessGuard.Posix
import all Process.SessionServerOutput
import all Process.InvocationLoopSource

public section

namespace Process.SessionIterationUnique

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

variable {world : Type} {Op Target : Type → Type} {α β γ : Type}

private structure ReceivePath (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (initial : SupervisorState)
    (invocation : Nat) (before : world) (operation : RawOperation α) (token : Nat) (calledAt : world) where
  current : SupervisorState
  trace : List (Event SessionServerCursor.Operation)
  leaf : Nat
  enteredAt : world
  path : InvocationTreeSource.Path io tree SessionServerCursor.invoke (SessionServerCursor.program initial)
    invocation before trace (.consume current) leaf enteredAt
  entered : tree.entered (tree.left leaf)
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    operation token enteredAt calledAt

private theorem receive_path (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (iteration : SupervisorState) (invocation : Nat) (before : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt)
    (entered : scope.tree.entered invocation (superviseStep iteration) operation token before calledAt) :
    Nonempty (ReceivePath (io .server) scope.tree iteration invocation before operation token calledAt) := by
  rw [← SessionServerCursor.source_is_supervise_step, SessionServerCursor.SourceStep,
    SessionServerCursor.interpreter_is_generic] at entered
  obtain ⟨β, selected, trace, leaf, enteredAt, path, child⟩ := InvocationTreeSource.bare_entered_has_path (io .server)
    scope.tree SessionServerCursor.invoke (SessionServerCursor.program iteration) invocation before calledAt operation token entered
  have use := scope.uses owner began (scope.treeCalls child)
  cases selected with
  | consume current =>
    change scope.tree.entered leaf (consumeControl current) operation token enteredAt calledAt at child
    rcases scope.tree.bind_entered child with receiving | ⟨middle, returned, observed, impossible⟩
    · rw [← receive_source] at receiving
      exact ⟨⟨current, trace, leaf, enteredAt, path, receiving⟩⟩
    · exact False.elim (scope.tree.pure_never impossible)
  | _ => cases use

structure SharedReceive (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (iteration : SupervisorState) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world) where
  current : SupervisorState
  invocation : Nat
  enteredAt : world
  consumed : SessionServerCursor.ConsumeInvocation io iteration current before enteredAt
  first : tree.entered invocation
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    first firstToken enteredAt firstAt
  last : tree.entered invocation
    (receiveScript current.controlFd ⟨⟨current.heartbeat, current.registrations⟩, current.framer⟩).interpret
    last lastToken enteredAt lastAt

/-- Captured calls in one actual supervisor step share its sole receive
activation, including steps that have not returned. -/
theorem step_calls_share_receive (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (iteration : SupervisorState) (invocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world)
    (firstOwner : first.side = .server) (firstBegan : native.began first firstToken firstAt)
    (lastOwner : last.side = .server) (lastBegan : native.began last lastToken lastAt)
    (firstEntered : scope.tree.entered invocation (superviseStep iteration) first firstToken before firstAt)
    (lastEntered : scope.tree.entered invocation (superviseStep iteration) last lastToken before lastAt) :
    Nonempty (SharedReceive (io .server) scope.tree iteration before first firstToken firstAt last lastToken lastAt) := by
  obtain ⟨firstPath⟩ := receive_path io view process clientEndpoint serverEndpoint native entry initial started scope iteration
    invocation before first firstToken firstAt firstOwner firstBegan firstEntered
  obtain ⟨lastPath⟩ := receive_path io view process clientEndpoint serverEndpoint native entry initial started scope iteration
    invocation before last lastToken lastAt lastOwner lastBegan lastEntered
  have firstSource := firstPath.path.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _ _
  have lastSource := lastPath.path.observations (io .server) scope.tree SessionServerCursor.invoke _ _ _ _ _ _ _
  have firstInvoked : InvokesWhere (SessionServerCursor.Consumes firstPath.current) (SessionServerCursor.program iteration) firstPath.trace :=
    SessionOrigins.invokes_where _ _ _ _ firstSource.1 rfl
  have lastInvoked : InvokesWhere (SessionServerCursor.Consumes lastPath.current) (SessionServerCursor.program iteration) lastPath.trace :=
    SessionOrigins.invokes_where _ _ _ _ lastSource.1 rfl
  obtain ⟨signal, reaped, timeout, deadline, events, firstTrace⟩ :=
    SessionServerCursor.consume_invocation_trace iteration firstPath.current firstPath.trace firstInvoked
  obtain ⟨otherSignal, otherReaped, otherTimeout, otherDeadline, otherEvents, lastTrace⟩ :=
    SessionServerCursor.consume_invocation_trace iteration lastPath.current lastPath.trace lastInvoked
  obtain ⟨_, sameOperation, sameLeaf, sameAt⟩ := firstPath.path.equal_depth (io .server) scope.tree SessionServerCursor.invoke
    _ _ _ _ _ _ _ _ _ _ _ lastPath.path (by rw [firstTrace, lastTrace]; rfl)
  have sameCurrent : firstPath.current = lastPath.current := by
    injection sameOperation with resultType same
    exact SessionServerCursor.Operation.consume.inj same
  refine ⟨⟨firstPath.current, scope.tree.left firstPath.leaf, firstPath.enteredAt,
    ⟨firstPath.trace, firstInvoked, firstSource.2⟩, firstPath.entered, ?_⟩⟩
  change scope.tree.entered (scope.tree.left firstPath.leaf)
    (receiveScript firstPath.current.controlFd ⟨⟨firstPath.current.heartbeat, firstPath.current.registrations⟩, firstPath.current.framer⟩).interpret
    last lastToken firstPath.enteredAt lastAt
  rw [sameCurrent, sameLeaf, sameAt]
  exact lastPath.entered

private theorem iteration_call_has_step (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (owner : operation.side = .server) (began : native.began operation token calledAt) :
    scope.tree.entered (scope.tree.left (scope.activations.invocation (scope.positions.index token)))
      (superviseStep (scope.journal.entry (scope.positions.index token)).state) operation token
      (scope.journal.entry (scope.positions.index token)).before calledAt := by
  have actual := scope.activations.entered (scope.root owner began)
  simp only [superviseMachine, Program.interpret, Program.interpretFrom, superviseInvoke] at actual
  rcases scope.tree.bind_entered actual with direct | ⟨middle, value, returned, impossible⟩
  · exact direct
  · exact False.elim (scope.tree.pure_never impossible)

theorem equal_iteration_shares_receive (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (entry : SessionNativeEntry.Boundary (io .server) .server) (initial : SupervisorState) (started : world)
    (scope : SessionServerStack.SourceScope io view process clientEndpoint serverEndpoint native entry initial started)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world)
    (firstOwner : first.side = .server) (firstBegan : native.began first firstToken firstAt)
    (lastOwner : last.side = .server) (lastBegan : native.began last lastToken lastAt)
    (same : scope.positions.index firstToken = scope.positions.index lastToken) :
    Nonempty (SharedReceive (io .server) scope.tree (scope.journal.entry (scope.positions.index firstToken)).state
      (scope.journal.entry (scope.positions.index firstToken)).before first firstToken firstAt last lastToken lastAt) := by
  have firstEntered := iteration_call_has_step io view process clientEndpoint serverEndpoint native entry initial started scope
    first firstToken firstAt firstOwner firstBegan
  have lastEntered := iteration_call_has_step io view process clientEndpoint serverEndpoint native entry initial started scope
    last lastToken lastAt lastOwner lastBegan
  rw [← same] at lastEntered
  exact step_calls_share_receive io view process clientEndpoint serverEndpoint native entry initial started scope
    (scope.journal.entry (scope.positions.index firstToken)).state
    (scope.tree.left (scope.activations.invocation (scope.positions.index firstToken)))
    (scope.journal.entry (scope.positions.index firstToken)).before first firstToken firstAt last lastToken lastAt
    firstOwner firstBegan lastOwner lastBegan firstEntered lastEntered

private structure FramesPath (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state : ControlEffects.Receive.State daemonPid) (invocation : Nat) (before : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world) where
  frames : Array ByteArray
  trace : List (Event (ControlEffects.Receive.Operation daemonPid))
  leaf : Nat
  enteredAt : world
  path : InvocationTreeSource.Path io tree ControlEffects.Receive.invoke (ControlEffects.Receive.program descriptor state)
    invocation before trace (.frames descriptor state.control frames) leaf enteredAt
  entered : tree.entered leaf (ControlEffects.Frames.run descriptor state.control frames 0) operation token enteredAt calledAt

private def rawIsRead : {α : Type} → RawOperation α → Bool
  | _, .read _ _ _ => true
  | _, .write _ _ _ _ _ => false

private theorem frames_path (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (context : SessionEpochStart.Context io daemonPid) (state : ControlEffects.Receive.State daemonPid)
    (invocation : Nat) (before calledAt : world)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (actual : Fd) (payload : ByteArray) (offset count : USize) (token : Nat)
    (entered : tree.entered invocation (receiveScript context.descriptor state).interpret
      (.write .server actual payload offset count) token before calledAt)
    (ordered : context.position calledAt ≤ context.last) :
    Nonempty (FramesPath io tree context.descriptor state invocation before (.write .server actual payload offset count) token calledAt) := by
  rw [receive_source] at entered
  obtain ⟨β, selected, trace, leaf, enteredAt, path, child⟩ := InvocationTreeSource.checked_entered_has_path io tree
    ControlEffects.Receive.invoke (ControlEffects.Receive.program context.descriptor state) invocation before calledAt
    (.write .server actual payload offset count) token entered
  obtain ⟨invoked, observed⟩ := path.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _ _
  cases selected with
  | read descriptor maximum =>
    have called := treeCalls child
    simp only [ControlEffects.Receive.invoke, Posix.read] at called
    split at called
    · exact False.elim (entry.pure_inv called)
    ·
      change entry.calls (RawOperation.read .server descriptor maximum).invoke _ _ _ _ at called
      have same := (entry.native_inv rfl called).1
      have impossible := congrArg (fun operation : Sigma RawOperation => rawIsRead operation.2) same
      cases impossible
  | frames descriptor control frames =>
    have selecting := SessionOrigins.invokes_where _ _ _
      (ControlEffects.Receive.Operation.DispatchesSource descriptor control frames) invoked ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, _, _, _, _⟩ := ControlEffects.Receive.frames_invocation_source context.descriptor descriptor state control frames trace selecting
    exact ⟨⟨frames, trace, leaf, enteredAt, path, child⟩⟩
  | send descriptor response =>
    have called := treeCalls child
    change entry.calls ((SendEffects.program descriptor response).interpret SendEffects.invoke)
      (.write .server actual payload offset count) token enteredAt calledAt at called
    rw [← send_source] at called
    have raw := SessionNativeEntry.entry_has_raw_origin io .server entry (sendScript descriptor response) (SessionInterleaving.send_only descriptor response)
      (.write .server actual payload offset count) token enteredAt calledAt called
    obtain ⟨sender⟩ := SessionOrigins.send_origin io descriptor response _ enteredAt calledAt raw
    obtain ⟨same, full | ⟨chunk, handled, _, invalid, _, sourceTrace⟩⟩ :=
      FrameDirectSource.receive_send_has_read_or_full_buffer context.descriptor descriptor state response trace invoked
    · obtain ⟨bytes, completed, _, delivered, _, _, _, _⟩ := SessionServerOutput.input_history_journals io context.runtime
        context.sent context.received context.writes context.reads context.descriptor context.outputNative context.inputNative
        context.quiet context.silent context.initial state context.started before history
      rw [context.empty] at delivered
      have bounded := FrameDirectSource.delivered_pending_size_bound bytes state.framer completed delivered
      omega
    · rw [sourceTrace] at observed
      cases observed with
      | cons read rest =>
        cases rest with
        | cons dispatched done =>
          cases done
          have readyBefore := SessionWriterBounds.observations_ordered io context.position context.ioOrdered WriteEffects.invoke
            enteredAt calledAt sender.writer.trace sender.writer.observed
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid, _, _, _⟩ :=
            SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
              context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial state
              context.started before _ context.empty context.sentEmpty context.receivedEmpty history chunk _ read
              context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
              context.client context.source context.clientSentEmpty context.clientReceivedEmpty
              (Nat.le_trans (context.ioOrdered dispatched) (Nat.le_trans readyBefore ordered)) (context.inputFifo _) (context.outputFifo _)
          exact False.elim (invalid valid)

structure SharedFrames (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state : ControlEffects.Receive.State daemonPid) (receiveInvocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world) where
  bytes : ByteArray
  readAt : world
  read : io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
    before (.ok bytes) readAt
  receiving : InvokesWhere
    (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control (state.framer.feed bytes).frames)
    (ControlEffects.Receive.program descriptor state)
    [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩]
  invocation : Nat
  path : InvocationTreeSource.Path io tree ControlEffects.Receive.invoke
    (ControlEffects.Receive.program descriptor state) receiveInvocation before
    [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩]
    (.frames descriptor state.control (state.framer.feed bytes).frames) invocation readAt
  first : tree.entered invocation (ControlEffects.Frames.run descriptor state.control (state.framer.feed bytes).frames 0)
    first firstToken readAt firstAt
  last : tree.entered invocation (ControlEffects.Frames.run descriptor state.control (state.framer.feed bytes).frames 0)
    last lastToken readAt lastAt
  bounded : (state.framer.feed bytes).frames.size ≤ 1

private def frameArray : Sigma (ControlEffects.Receive.Operation daemonPid) → Array ByteArray
  | ⟨_, .frames _ _ frames⟩ => frames
  | _ => #[]

theorem receive_calls_share_frames (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (context : SessionEpochStart.Context io daemonPid) (state : ControlEffects.Receive.State daemonPid)
    (invocation : Nat) (before : world)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (firstFd lastFd : Fd) (firstBytes lastBytes : ByteArray) (firstOffset firstCount lastOffset lastCount : USize)
    (firstToken lastToken : Nat) (firstAt lastAt : world)
    (firstEntered : tree.entered invocation (receiveScript context.descriptor state).interpret
      (.write .server firstFd firstBytes firstOffset firstCount) firstToken before firstAt)
    (lastEntered : tree.entered invocation (receiveScript context.descriptor state).interpret
      (.write .server lastFd lastBytes lastOffset lastCount) lastToken before lastAt)
    (firstOrdered : context.position firstAt ≤ context.last) (lastOrdered : context.position lastAt ≤ context.last) :
    Nonempty (SharedFrames io tree context.descriptor state invocation before
      (.write .server firstFd firstBytes firstOffset firstCount) firstToken firstAt
      (.write .server lastFd lastBytes lastOffset lastCount) lastToken lastAt) := by
  obtain ⟨firstPath⟩ := frames_path io tree entry treeCalls context state invocation before firstAt history
    firstFd firstBytes firstOffset firstCount firstToken firstEntered firstOrdered
  obtain ⟨lastPath⟩ := frames_path io tree entry treeCalls context state invocation before lastAt history
    lastFd lastBytes lastOffset lastCount lastToken lastEntered lastOrdered
  have firstSource := firstPath.path.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _ _
  have lastSource := lastPath.path.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _ _
  have firstInvoked := SessionOrigins.invokes_where _ _ _
    (ControlEffects.Receive.Operation.DispatchesSource context.descriptor state.control firstPath.frames) firstSource.1 ⟨rfl, rfl, rfl⟩
  have lastInvoked := SessionOrigins.invokes_where _ _ _
    (ControlEffects.Receive.Operation.DispatchesSource context.descriptor state.control lastPath.frames) lastSource.1 ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, bytes, _, firstFrames, firstTrace⟩ := ControlEffects.Receive.frames_invocation_source
    context.descriptor context.descriptor state state.control firstPath.frames firstPath.trace firstInvoked
  obtain ⟨_, _, otherBytes, _, _, lastTrace⟩ := ControlEffects.Receive.frames_invocation_source
    context.descriptor context.descriptor state state.control lastPath.frames lastPath.trace lastInvoked
  obtain ⟨_, sameOperation, sameLeaf, sameAt⟩ := firstPath.path.equal_depth io tree ControlEffects.Receive.invoke
    _ _ _ _ _ _ _ _ _ _ _ lastPath.path (by rw [firstTrace, lastTrace]; rfl)
  have sameFrames : firstPath.frames = lastPath.frames := congrArg frameArray sameOperation
  have firstCall := firstPath.entered
  rw [firstFrames] at firstCall
  have lastCall : tree.entered firstPath.leaf (ControlEffects.Frames.run context.descriptor state.control (state.framer.feed bytes).frames 0)
      (.write .server lastFd lastBytes lastOffset lastCount) lastToken firstPath.enteredAt lastAt := by
    rw [← firstFrames, sameFrames, sameLeaf, sameAt]
    exact lastPath.entered
  have observed := firstSource.2
  rw [firstTrace] at observed
  cases observed with
  | cons read done =>
    cases done
    have called := treeCalls firstCall
    rw [← frames_source] at called
    have raw := SessionNativeEntry.entry_has_raw_origin io .server entry
      (framesScript context.descriptor state.control (state.framer.feed bytes).frames 0)
      (SessionInterleaving.frames_only context.descriptor state.control (state.framer.feed bytes).frames 0)
      _ firstToken firstPath.enteredAt firstAt called
    have readBefore := SessionWriterBounds.raw_invocation_ordered io context.position context.ioOrdered _ _ _ _ raw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bounded, _, _⟩ :=
      SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
        context.descriptor context.outputNative context.inputNative context.quiet context.silent context.initial state
        context.started before firstPath.enteredAt context.empty context.sentEmpty context.receivedEmpty history bytes _ read
        context.clientSent context.clientReceived context.position context.sentMonotone context.receivedMonotone context.first context.last
        context.client context.source context.clientSentEmpty context.clientReceivedEmpty
        (Nat.le_trans readBefore firstOrdered) (context.inputFifo _) (context.outputFifo _)
    exact ⟨⟨bytes, firstPath.enteredAt, read, by simpa only [firstFrames, firstTrace] using firstInvoked,
      firstPath.leaf, by rw [← firstFrames, ← firstTrace]; exact firstPath.path,
      firstCall, lastCall, bounded⟩⟩

private theorem exhausted_no_entry (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd) (frames : Array ByteArray)
    (state : Nat × ControlEffects.State daemonPid) (invocation : Nat) (before calledAt : world)
    (operation : RawOperation α) (token : Nat) (bounded : frames.size ≤ state.1)
    (entered : InvocationLoopSource.Entered io tree (ControlEffects.Frames.machine descriptor frames)
      ControlEffects.Frames.invoke operation token calledAt invocation state before) : False := by
  have absent : frames[state.1]? = none := Array.getElem?_eq_none_iff.mpr bounded
  cases entered with
  | here actual =>
    simp only [ControlEffects.Frames.machine, absent, Program.interpret, Program.interpretFrom] at actual
    exact tree.pure_never actual
  | next returned actual continued rest =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.Frames.invoke _ _ _ _ returned actual
    have executed := (run.observations io tree ControlEffects.Frames.invoke _ _ _ _ _ _).1
    rw [continued] at executed
    simp only [ControlEffects.Frames.machine, absent] at executed
    cases executed

private theorem singleton_entry (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (descriptor : Fd) (frames : Array ByteArray) (state : ControlEffects.State daemonPid)
    (invocation : Nat) (before calledAt : world) (operation : RawOperation α) (token : Nat)
    (bounded : frames.size ≤ 1)
    (entered : tree.entered invocation (ControlEffects.Frames.run descriptor state frames 0) operation token before calledAt) :
    ∃ bytes, frames[0]? = some bytes ∧
      tree.entered (tree.left (tree.left invocation)) (ControlEffects.run descriptor state bytes) operation token before calledAt := by
  have raw := runtime.entered_unfolds (ControlEffects.Frames.machine descriptor frames) ControlEffects.Frames.invoke
    invocation (0, state) operation token before calledAt entered
  cases raw with
  | here actual =>
    cases present : frames[0]? with
    | none =>
      simp only [ControlEffects.Frames.machine, present, Program.interpret, Program.interpretFrom] at actual
      exact False.elim (tree.pure_never actual)
    | some bytes =>
      simp only [ControlEffects.Frames.machine, present, Program.interpret, Program.interpretFrom] at actual
      rcases tree.bind_entered actual with direct | ⟨middle, returned, observed, impossible⟩
      · exact ⟨bytes, rfl, direct⟩
      · exact False.elim (tree.pure_never impossible)
  | next returned actual continued rest =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.Frames.invoke _ _ _ _ returned actual
    have executed := (run.observations io tree ControlEffects.Frames.invoke _ _ _ _ _ _).1
    rw [continued] at executed
    obtain ⟨_, _, _, index, _, _⟩ := SessionServerOutput.frames_step_next descriptor frames _ _ trace executed
    exact False.elim (exhausted_no_entry io tree descriptor frames _ _ _ _ operation token (by rw [index]; exact bounded) rest)

structure SharedFrame (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd) (frames : Array ByteArray)
    (state : ControlEffects.State daemonPid) (framesInvocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world) where
  bytes : ByteArray
  present : frames[0]? = some bytes
  invocation : Nat
  canonical : invocation = tree.left (tree.left framesInvocation)
  first : tree.entered invocation (ControlEffects.run descriptor state bytes) first firstToken before firstAt
  last : tree.entered invocation (ControlEffects.run descriptor state bytes) last lastToken before lastAt

theorem frames_calls_share_frame (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (descriptor : Fd) (frames : Array ByteArray) (state : ControlEffects.State daemonPid)
    (invocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world)
    (bounded : frames.size ≤ 1)
    (firstEntered : tree.entered invocation (ControlEffects.Frames.run descriptor state frames 0) first firstToken before firstAt)
    (lastEntered : tree.entered invocation (ControlEffects.Frames.run descriptor state frames 0) last lastToken before lastAt) :
    Nonempty (SharedFrame io tree descriptor frames state invocation before first firstToken firstAt last lastToken lastAt) := by
  obtain ⟨bytes, present, firstCall⟩ := singleton_entry io tree runtime descriptor frames state invocation before firstAt first firstToken bounded firstEntered
  obtain ⟨otherBytes, otherPresent, lastCall⟩ := singleton_entry io tree runtime descriptor frames state invocation before lastAt last lastToken bounded lastEntered
  have same : bytes = otherBytes := Option.some.inj (present.symm.trans otherPresent)
  exact ⟨⟨bytes, present, tree.left (tree.left invocation), rfl, firstCall, same ▸ lastCall⟩⟩

private theorem final_paths_agree (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io Target) (invoke : ∀ {β}, Op β → IO β)
    (select : ∀ {β}, Op β → Bool) (source : Program Op α)
    (final : FrameResponseSource.FinalCalls select source) (invocation : Nat) (before : world)
    (firstTrace lastTrace : List (Event Op)) (first : Op β) (last : Op γ)
    (firstLeaf lastLeaf : Nat) (firstAt lastAt : world)
    (firstPath : InvocationTreeSource.Path io tree invoke source invocation before firstTrace first firstLeaf firstAt)
    (lastPath : InvocationTreeSource.Path io tree invoke source invocation before lastTrace last lastLeaf lastAt)
    (firstSelected : select first = true) (lastSelected : select last = true) :
    (⟨β, first⟩ : Sigma Op) = ⟨γ, last⟩ ∧ firstLeaf = lastLeaf ∧ firstAt = lastAt := by
  induction firstPath generalizing γ lastTrace last lastLeaf lastAt with
  | here =>
    cases lastPath with
    | here => exact ⟨rfl, rfl, rfl⟩
    | step returned rest =>
      obtain ⟨value, empty⟩ := final.1 firstSelected _
      rw [empty] at rest
      cases rest
  | step returned rest ih =>
    cases lastPath with
    | here =>
      obtain ⟨value, empty⟩ := final.1 lastSelected _
      rw [empty] at rest
      cases rest
    | step actual following =>
      obtain ⟨rfl, rfl⟩ := tree.unique returned actual
      exact ih (final.2 _) _ _ _ _ following firstSelected lastSelected

private theorem selected_entries_share (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io Target) (invoke : ∀ {β}, Op β → IO β)
    (select : ∀ {β}, Op β → Bool) (source : Program Op α)
    (final : FrameResponseSource.FinalCalls select source) (invocation : Nat) (before : world)
    (first : Target β) (firstToken : Nat) (firstAt : world)
    (last : Target γ) (lastToken : Nat) (lastAt : world)
    (firstEntered : tree.entered invocation (source.interpret invoke) first firstToken before firstAt)
    (lastEntered : tree.entered invocation (source.interpret invoke) last lastToken before lastAt)
    (classifyFirst : ∀ {δ} (operation : Op δ) leaf enteredAt,
      tree.entered leaf (invoke operation) first firstToken enteredAt firstAt → select operation = true)
    (classifyLast : ∀ {δ} (operation : Op δ) leaf enteredAt,
      tree.entered leaf (invoke operation) last lastToken enteredAt lastAt → select operation = true) :
    ∃ (δ : Type) (operation : Op δ) (leaf : Nat) (enteredAt : world) (trace : List (Event Op)),
      InvocationTreeSource.Path io tree invoke source invocation before trace operation leaf enteredAt ∧ select operation = true ∧
      tree.entered leaf (invoke operation) first firstToken enteredAt firstAt ∧
      tree.entered leaf (invoke operation) last lastToken enteredAt lastAt := by
  obtain ⟨δ, operation, firstTrace, firstLeaf, enteredAt, firstPath, firstCall⟩ :=
    InvocationTreeSource.checked_entered_has_path io tree invoke source invocation before firstAt first firstToken firstEntered
  obtain ⟨ε, other, lastTrace, lastLeaf, otherAt, lastPath, lastCall⟩ :=
    InvocationTreeSource.checked_entered_has_path io tree invoke source invocation before lastAt last lastToken lastEntered
  have selected := classifyFirst operation firstLeaf enteredAt firstCall
  obtain ⟨same, sameLeaf, sameAt⟩ := final_paths_agree io tree invoke select source final invocation before
    firstTrace lastTrace operation other firstLeaf lastLeaf enteredAt otherAt firstPath lastPath selected
    (classifyLast other lastLeaf otherAt lastCall)
  cases same
  subst lastLeaf otherAt
  exact ⟨δ, operation, firstLeaf, enteredAt, firstTrace, firstPath, selected, firstCall, lastCall⟩

private theorem custody_entry_is_send (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (operation : CustodyEffects.Operation daemonPid α) (leaf : Nat) (before calledAt : world)
    (target : RawOperation β) (token : Nat)
    (entered : tree.entered leaf (CustodyEffects.invoke operation) target token before calledAt) :
    FrameResponseSource.custodySend operation = true := by
  have called := treeCalls entered
  rw [← custody_operation_source] at called
  have raw := SessionNativeEntry.entry_has_raw_origin io .server entry (custodyOperation operation)
    (SessionInterleaving.custody_only descriptor inventory request operation) target token before calledAt called
  cases operation with
  | register inventory group =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.register inventory group))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ raw)
  | abort inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.abort inventory token))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ raw)
  | signal inventory token signal =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.signal inventory token signal))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ raw)
  | release inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.release inventory token))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ raw)
  | send => rfl

structure SharedSend (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world) where
  descriptor : Fd
  response : Response
  invocation : Nat
  readyAt : world
  first : tree.entered invocation ((SendEffects.program descriptor response).interpret SendEffects.invoke)
    first firstToken readyAt firstAt
  last : tree.entered invocation ((SendEffects.program descriptor response).interpret SendEffects.invoke)
    last lastToken readyAt lastAt

theorem custody_calls_share_send (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (invocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world)
    (firstEntered : tree.entered invocation ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      first firstToken before firstAt)
    (lastEntered : tree.entered invocation ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      last lastToken before lastAt) : Nonempty (SharedSend io tree first firstToken firstAt last lastToken lastAt) := by
  obtain ⟨γ, operation, leaf, readyAt, trace, path, selected, firstCall, lastCall⟩ := selected_entries_share io tree CustodyEffects.invoke
    FrameResponseSource.custodySend (CustodyEffects.program descriptor inventory request)
    (FrameResponseSource.custody_sends_are_final descriptor inventory request) invocation before first firstToken firstAt last lastToken lastAt
    firstEntered lastEntered
    (fun operation leaf before entered => custody_entry_is_send io tree entry treeCalls descriptor inventory request operation leaf before firstAt first firstToken entered)
    (fun operation leaf before entered => custody_entry_is_send io tree entry treeCalls descriptor inventory request operation leaf before lastAt last lastToken entered)
  cases operation with
  | send actual response => exact ⟨⟨actual, response, leaf, readyAt, firstCall, lastCall⟩⟩
  | _ => cases selected

private theorem frame_entry_is_response (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (operation : ControlEffects.Operation daemonPid α) (leaf : Nat) (before calledAt : world)
    (target : RawOperation β) (token : Nat)
    (entered : tree.entered leaf (ControlEffects.invoke operation) target token before calledAt) :
    FrameResponseSource.responseTransaction operation = true := by
  cases operation with
  | clock =>
    have called := treeCalls entered
    rw [← control_operation_source] at called
    have raw := SessionNativeEntry.entry_has_raw_origin io .server entry (controlOperation (.clock (daemonPid := daemonPid)))
      (SessionInterleaving.control_only descriptor state bytes _) target token before calledAt called
    exact False.elim (SessionOrigins.NoRaw.excludes io clockScript SessionOrigins.clock_no_raw _ _ _ raw)
  | send | custody => rfl

theorem frame_calls_share_send (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray)
    (invocation : Nat) (before : world)
    (first : RawOperation α) (firstToken : Nat) (firstAt : world)
    (last : RawOperation β) (lastToken : Nat) (lastAt : world)
    (firstEntered : tree.entered invocation (ControlEffects.run descriptor state bytes) first firstToken before firstAt)
    (lastEntered : tree.entered invocation (ControlEffects.run descriptor state bytes) last lastToken before lastAt) :
    Nonempty (SharedSend io tree first firstToken firstAt last lastToken lastAt) := by
  obtain ⟨γ, operation, leaf, readyAt, trace, path, selected, firstCall, lastCall⟩ := selected_entries_share io tree ControlEffects.invoke
    FrameResponseSource.responseTransaction (ControlEffects.frame descriptor state bytes)
    (FrameResponseSource.frame_response_transactions_are_final descriptor state bytes) invocation before first firstToken firstAt last lastToken lastAt
    firstEntered lastEntered
    (fun operation leaf before entered => frame_entry_is_response io tree entry treeCalls descriptor state bytes operation leaf before firstAt first firstToken entered)
    (fun operation leaf before entered => frame_entry_is_response io tree entry treeCalls descriptor state bytes operation leaf before lastAt last lastToken entered)
  cases operation with
  | clock => cases selected
  | send actual response => exact ⟨⟨actual, response, leaf, readyAt, firstCall, lastCall⟩⟩
  | custody actual inventory request =>
    exact custody_calls_share_send io tree entry treeCalls actual inventory request leaf readyAt
      first firstToken firstAt last lastToken lastAt firstCall lastCall

theorem shared_send_payloads_parse (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (firstFd lastFd : Fd) (firstBytes lastBytes : ByteArray) (firstOffset firstCount lastOffset lastCount : USize)
    (firstToken lastToken : Nat) (firstAt lastAt : world)
    (shared : SharedSend io tree (.write .server firstFd firstBytes firstOffset firstCount) firstToken firstAt
      (.write .server lastFd lastBytes lastOffset lastCount) lastToken lastAt) :
    Process.Guard.Client.parseResponseBytes firstBytes = Process.Guard.Client.parseResponseBytes lastBytes := by
  have firstEntered := shared.first
  have lastEntered := shared.last
  rw [← send_source] at firstEntered lastEntered
  have firstRaw := SessionTreeOrigins.entered_has_raw_origin io tree runtime .server entry treeCalls
    (sendScript shared.descriptor shared.response) (fun operation => SessionInterleaving.send_only shared.descriptor shared.response operation) shared.invocation
    _ firstToken shared.readyAt firstAt firstEntered
  have lastRaw := SessionTreeOrigins.entered_has_raw_origin io tree runtime .server entry treeCalls
    (sendScript shared.descriptor shared.response) (fun operation => SessionInterleaving.send_only shared.descriptor shared.response operation) shared.invocation
    _ lastToken shared.readyAt lastAt lastEntered
  obtain ⟨first⟩ := SessionOrigins.send_origin io shared.descriptor shared.response _ shared.readyAt firstAt firstRaw
  obtain ⟨last⟩ := SessionOrigins.send_origin io shared.descriptor shared.response _ shared.readyAt lastAt lastRaw
  exact (SessionResponsePayload.SendOrigin.payload_parses io _ _ _ _ _ _ _ _ first).trans
    (SessionResponsePayload.SendOrigin.payload_parses io _ _ _ _ _ _ _ _ last).symm

structure CustodyWriter (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request) (invocation : Nat) (before : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world) where
  writer : SessionWriteCommit.Writer io descriptor inventory request before
  leaf : Nat
  path : InvocationTreeSource.Path io tree CustodyEffects.invoke (CustodyEffects.program descriptor inventory request)
    invocation before writer.custodyTrace (.send descriptor writer.response) leaf writer.readyAt
  entered : tree.entered leaf ((SendEffects.program descriptor writer.response).interpret SendEffects.invoke)
    operation token writer.readyAt calledAt
  called : writer.calledAt = calledAt
  same : HEq operation (RawOperation.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count))

theorem custody_call_has_writer (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (invocation : Nat) (before : world) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (entered : tree.entered invocation ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      operation token before calledAt) :
    Nonempty (CustodyWriter io tree descriptor inventory request invocation before operation token calledAt) := by
  obtain ⟨β, selected, trace, leaf, readyAt, path, call⟩ := InvocationTreeSource.checked_entered_has_path io tree
    CustodyEffects.invoke (CustodyEffects.program descriptor inventory request) invocation before calledAt operation token entered
  have selectedSend := custody_entry_is_send io tree entry treeCalls descriptor inventory request selected leaf readyAt calledAt operation token call
  cases selected with
  | send actual response =>
    obtain ⟨invoked, observed⟩ := path.observations io tree CustodyEffects.invoke _ _ _ _ _ _ _
    have sameDescriptor := FrameResponseSource.custody_send_uses_descriptor descriptor actual inventory request response trace invoked
    subst actual
    have sendCall := call
    change tree.entered leaf ((SendEffects.program descriptor response).interpret SendEffects.invoke) operation token readyAt calledAt at sendCall
    have rawCall := sendCall
    rw [← send_source] at rawCall
    have raw := SessionTreeOrigins.entered_has_raw_origin io tree runtime .server entry treeCalls
      (sendScript descriptor response) (fun operation => SessionInterleaving.send_only descriptor response operation)
      leaf operation token readyAt calledAt rawCall
    obtain ⟨sender⟩ := SessionOrigins.send_origin io descriptor response operation readyAt calledAt raw
    let writer : SessionWriteCommit.Writer io descriptor inventory request before := {
      response, readyAt, calledAt, custodyTrace := trace,
      responding := SessionOrigins.invokes_where _ _ _ _ invoked ⟨rfl, rfl⟩,
      executed := observed, payload := sender.payload, sendTrace := sender.trace,
      sending := sender.sending, writeTrace := sender.writer.trace,
      offset := sender.writer.offset, count := sender.writer.count,
      writing := sender.writer.writing, observed := sender.writer.observed }
    exact ⟨⟨writer, leaf, path, sendCall, rfl, sender.writer.same⟩⟩
  | _ => cases selectedSend

theorem CustodyWriter.registered_prefix (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (group : ProcessGroupId) (registration : RegistrationToken)
    (invocation : Nat) (before : world) (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : CustodyWriter io tree descriptor inventory (.register group) invocation before operation token calledAt)
    (response : source.writer.response = .registered registration) :
    ∃ (returned : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
      (next : RegistrationInventory daemonPid),
      returned.val = .registered registration next ∧
      source.writer.custodyTrace = [⟨_, .register inventory group, returned⟩] ∧
      tree.returned (tree.left invocation)
        ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke) before returned source.writer.readyAt := by
  have invoked := source.writer.responding
  rw [response] at invoked
  obtain ⟨returned, next, accepted, trace⟩ := CustodyEffects.register_send_exact descriptor inventory group registration _ invoked
  have path := source.path
  rw [trace, response] at path
  generalize leafEq : source.leaf = leaf at path
  cases path with
  | step registered rest =>
    simp only [accepted, CustodyEffects.respond] at rest
    cases rest with
    | here => exact ⟨returned, next, accepted, trace, registered⟩

theorem registered_invocation_returns (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (inventory admitted next : RegistrationInventory daemonPid) (group : ProcessGroupId) (token : RegistrationToken)
    (invocation : Nat) (before readyAt after : world)
    (registered : CustodyEffects.Checked (AdmissionEffects.registerProgram inventory group))
    (registration : tree.returned (tree.left invocation)
      ((AdmissionEffects.registerProgram inventory group).interpret AdmissionEffects.invoke) before registered readyAt)
    (accepted : registered.val = .registered token admitted)
    (checked : CustodyEffects.Checked (CustodyEffects.program descriptor inventory (.register group)))
    (returned : tree.returned invocation
      ((CustodyEffects.program descriptor inventory (.register group)).interpret CustodyEffects.invoke) before checked after)
    (continued : checked.val = .continue next) :
    admitted = next ∧
      ∃ sent : CustodyEffects.Checked (SendEffects.program descriptor (.registered token)),
        tree.returned (tree.left (tree.right invocation))
          ((SendEffects.program descriptor (.registered token)).interpret SendEffects.invoke) readyAt sent after ∧ sent.val = true := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree CustodyEffects.invoke _ invocation before after checked returned
  rw [continued] at run
  simp only [CustodyEffects.program] at run
  cases run with
  | call first rest =>
    obtain ⟨rfl, rfl⟩ := tree.unique registration first
    simp only [accepted, CustodyEffects.respond] at rest
    cases rest with
    | @call _ operation callStart sent middle _ remaining outcome final callId sentIO last =>
      cases success : sent.val <;> simp only [success, Bool.false_eq_true, ↓reduceIte] at last <;> cases last
      exact ⟨rfl, sent, sentIO, success⟩

end Process.SessionIterationUnique
