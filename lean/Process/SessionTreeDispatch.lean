module

public import Process.SessionIterationUnique
public import Process.SessionCustodyOrigin
import all Process.SessionIterationUnique
import all Process.SessionOrigins
import all Process.SessionScript
import all Process.SessionEpochStart
import all ProcessGuard.ControlEffects

public section

namespace Process.SessionTreeDispatch

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript Process.SessionClientHistory

private theorem dispatch_parses (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (request : Request)
    (selected : InvokesWhere (ControlEffects.Operation.Dispatches descriptor state.registrations request)
      (ControlEffects.frame descriptor state bytes) []) :
    parseRequestBytes bytes = .ok request ∧ request ≠ .ping := by
  unfold ControlEffects.frame at selected
  split at selected
  · cases selected with
    | here impossible => cases impossible
  · rename_i command parsed
    cases command <;> simp only [ControlEffects.request] at selected
    case ping => cases selected with
      | here impossible => cases impossible
    all_goals
      cases selected with
      | here source =>
        obtain ⟨_, _, same⟩ := source
        subst request
        exact ⟨parsed, by intro impossible; cases impossible⟩

structure Dispatch (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation)
    (context : SessionEpochStart.Context io daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (before : world) (receiveInvocation : Nat)
    (operation : RawOperation (SysResult USize)) (token : Nat) (calledAt : world) where
  dispatch : ControlObservation.RequestDispatch io context.descriptor context.initial context.started
  quiet : dispatch.quiet = context.quiet
  stateEq : dispatch.state = state
  beforeEq : dispatch.before = before
  current : dispatch.current = state.control
  atRead : dispatch.dispatchAt = dispatch.readAt
  frameInvocation : Nat
  frameEntered : tree.entered frameInvocation
    (ControlEffects.run context.descriptor dispatch.current dispatch.selected) operation token dispatch.dispatchAt calledAt
  custodyEntered : tree.entered (tree.left frameInvocation)
    ((CustodyEffects.program context.descriptor dispatch.current.registrations dispatch.command).interpret CustodyEffects.invoke)
    operation token dispatch.dispatchAt calledAt
  source : SessionIterationUnique.CustodyWriter io tree context.descriptor dispatch.current.registrations dispatch.command
    (tree.left frameInvocation) dispatch.dispatchAt operation token calledAt
  ordered : context.position dispatch.readAt ≤ context.last
  framesInvocation : Nat
  framesEntered : tree.entered framesInvocation
    (ControlEffects.Frames.run context.descriptor state.control dispatch.frames 0)
    operation token dispatch.readAt calledAt
  receivePath : InvocationTreeSource.Path io tree ControlEffects.Receive.invoke
    (ControlEffects.Receive.program context.descriptor state) receiveInvocation before dispatch.receiveTrace
    (.frames context.descriptor state.control dispatch.frames) framesInvocation dispatch.readAt
  frameSource : frameInvocation = tree.left (tree.left framesInvocation)
  firstFrame : dispatch.frames[0]? = some dispatch.selected
  frameBound : dispatch.frames.size ≤ 1

/-- A captured response write is attributed to the dispatch and custody writer
in its actual receive activation. -/
theorem non_ping_write_has_dispatch (io : Side → MonadSemantics IO world)
    (view : Process.SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (tree : InvocationTreeSource.Boundary (io .server) RawOperation)
    (runtime : InvocationLoopSource.Boundary (io .server) tree)
    (entry : SessionNativeEntry.Boundary (io .server) .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (context : SessionEpochStart.Context (io .server) daemonPid)
    (state : ControlEffects.Receive.State daemonPid) (invocation : Nat) (before calledAt : world)
    (history : ChannelEpoch.InputHistory (io .server) context.descriptor context.quiet context.initial context.started state before)
    (actual : Fd) (payload : ByteArray) (offset count : USize) (token : Nat)
    (entered : tree.entered invocation (receiveScript context.descriptor state).interpret
      (.write .server actual payload offset count) token before calledAt)
    (prior : List Packet) (current : Packet) (client : context.client = prior ++ [current]) (notPing : current.request ≠ .ping)
    (calledBeforeEnd : context.position calledAt ≤ context.last)
    (serverSent : ∀ state, context.sent context.descriptor state = view.sent serverEndpoint state)
    (result : SysResult USize) (commitBefore commitAfter : world)
    (writeQuiet : view.sent serverEndpoint commitBefore = view.sent serverEndpoint calledAt)
    (committed : native.committed (.write .server actual payload offset count) token result commitBefore commitAfter)
    (fifo : (replyBytes context.client).IsPrefix (view.sent serverEndpoint commitAfter)) :
    Nonempty (Dispatch (io .server) tree context state before invocation (.write .server actual payload offset count) token calledAt) := by
  obtain ⟨received⟩ := SessionIterationUnique.receive_calls_share_frames (io .server) tree entry treeCalls context state invocation before history
    actual actual payload payload offset count offset count token token calledAt calledAt entered entered calledBeforeEnd calledBeforeEnd
  obtain ⟨selected⟩ := SessionIterationUnique.frames_calls_share_frame (io .server) tree runtime context.descriptor
    (state.framer.feed received.bytes).frames state.control received.invocation received.readAt
    _ token calledAt _ token calledAt received.bounded received.first received.first
  have frameEntered := selected.first
  have controlEntered := frameEntered
  rw [← control_source] at controlEntered
  have raw := SessionTreeOrigins.entered_has_raw_origin (io .server) tree runtime .server entry treeCalls
    (controlScript context.descriptor state.control selected.bytes)
    (SessionInterleaving.control_only context.descriptor state.control selected.bytes) selected.invocation
    _ token received.readAt calledAt controlEntered
  obtain ⟨control⟩ := SessionOrigins.control_origin (io .server) context.descriptor state.control selected.bytes _ received.readAt calledAt raw
  have selecting : (ControlEffects.Frames.machine context.descriptor (state.framer.feed received.bytes).frames).Invokes
      (0, state.control) [] (.dispatch context.descriptor state.control selected.bytes) := by
    apply Machine.Invokes.here
    simp only [ControlEffects.Frames.machine, selected.present]
    exact .here
  let frame : SessionResponseOrigin.Frames (io .server) context.descriptor state
      (.write .server actual payload offset count) before calledAt := {
    frames := (state.framer.feed received.bytes).frames,
    trace := [⟨_, .read context.descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok received.bytes⟩],
    readAt := received.readAt, selected := received.receiving,
    observed := .cons received.read .nil,
    origin := {
      trace := [], current := state.control, selected := selected.bytes,
      dispatchAt := received.readAt, selecting, observed := .nil, control } }
  cases control with
  | direct response trace readyAt selectedSend observed sender =>
    have respondingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered ControlEffects.invoke
      received.readAt readyAt trace observed
    have writingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered WriteEffects.invoke
      readyAt calledAt sender.writer.trace sender.writer.observed
    have readBeforeEnd := Nat.le_trans respondingBefore (Nat.le_trans writingBefore calledBeforeEnd)
    have representable : sender.writer.offset < USize.size := by
      have bound := (Channel.write_invocation_prefix context.descriptor context.descriptor sender.payload sender.payload
        0 sender.writer.offset sender.writer.count sender.writer.trace sender.writer.writing).2.2.2.1
      exact Nat.lt_of_lt_of_le bound (SendEffects.written_buffer_bounded context.descriptor response sender.payload sender.trace sender.sending)
    obtain ⟨encoding, emitted, remaining, output, checked⟩ := SessionWriterBounds.SendOrigin.committed_prefix io view process clientEndpoint serverEndpoint
      native context.sent context.descriptor serverSent context.writes response _ readyAt calledAt sender token result commitBefore commitAfter
      representable writeQuiet committed
    have quiet := SessionWriterBounds.direct_frame_preserves_output_before_send (io .server) (context.sent context.descriptor) context.outputNative
      context.descriptor state.control selected.bytes response trace received.readAt readyAt selectedSend observed
    have parsed := SessionResponseOrigin.frame_response_has_current_request (io .server) context state before calledAt history _ frame prior current client
      readBeforeEnd response encoding readyAt quiet (view.sent serverEndpoint commitAfter) emitted remaining
      (by rw [serverSent]; exact output) checked fifo
    exact False.elim (FrameDirectSource.parsed_request_has_no_direct_send context.descriptor context.descriptor state.control
      selected.bytes current.request parsed notPing response trace selectedSend)
  | custody request dispatched writer called same =>
    obtain ⟨parsed, nonPing⟩ := dispatch_parses context.descriptor state.control selected.bytes request dispatched
    have custodyEntered := frameEntered
    simp only [ControlEffects.run, ControlEffects.frame, parsed,
      ControlEffects.request_is_one_dispatch context.descriptor state.control request nonPing,
      Program.interpret, Program.interpretFrom] at custodyEntered
    rcases tree.bind_entered custodyEntered with custodyEntered | ⟨_, _, _, impossible⟩
    · obtain ⟨source⟩ := SessionIterationUnique.custody_call_has_writer (io .server) tree runtime entry treeCalls context.descriptor
        state.control.registrations request (tree.left selected.invocation) received.readAt _ token calledAt custodyEntered
      have respondingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered CustodyEffects.invoke
        received.readAt source.writer.readyAt source.writer.custodyTrace source.writer.executed
      have writingBefore := SessionWriterBounds.observations_ordered (io .server) context.position context.ioOrdered WriteEffects.invoke
        source.writer.readyAt source.writer.calledAt source.writer.writeTrace source.writer.observed
      rw [source.called] at writingBefore
      let dispatch : ControlObservation.RequestDispatch (io .server) context.descriptor context.initial context.started := {
        state, before, readAt := received.readAt, dispatchAt := received.readAt, quiet := context.quiet, history,
        frames := frame.frames, receiveTrace := frame.trace, receiving := frame.selected, received := frame.observed,
        frameTrace := [], current := state.control, selected := selected.bytes, selecting,
        framed := .nil, command := request, dispatchTrace := [], dispatching := dispatched }
      exact ⟨⟨dispatch, rfl, rfl, rfl, rfl, rfl, selected.invocation, frameEntered, custodyEntered, source,
        Nat.le_trans respondingBefore (Nat.le_trans writingBefore calledBeforeEnd), received.invocation, received.first,
        received.path, selected.canonical, selected.present, received.bounded⟩⟩
    · exact False.elim (tree.pure_never impossible)

end Process.SessionTreeDispatch
