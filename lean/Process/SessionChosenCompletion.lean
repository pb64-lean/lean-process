module

public import Process.SessionTreeDispatch
public import Process.SessionFixedAdmission
public import Process.SessionRegistrationSource
import all Process.SessionCompletedReceive
import all Process.SessionCompletedFrames
import all Process.InvocationTreeSource
import all Process.InvocationLoopSource
import all ProcessGuard.ControlEffects
import all Process.SessionTreeDispatch
import all Process.SessionInitializedSource

public section

namespace Process.SessionChosenCompletion

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex

theorem receive_path_returns_frames (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state next : ControlEffects.Receive.State daemonPid) (invocation framesInvocation : Nat)
    (before readAt after calledAt : world) (frames : Array ByteArray)
    (trace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (operation : RawOperation α) (token : Nat)
    (path : InvocationTreeSource.Path io tree ControlEffects.Receive.invoke
      (ControlEffects.Receive.program descriptor state) invocation before trace
      (.frames descriptor state.control frames) framesInvocation readAt)
    (entered : tree.entered framesInvocation (ControlEffects.Frames.run descriptor state.control frames 0) operation token readAt calledAt)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program descriptor state))
    (returned : tree.returned invocation (ControlEffects.Receive.run descriptor state) before received after)
    (continued : received.val = .consumed next) :
    ∃ source : SessionCompletedReceive.Frames io tree descriptor state next before after operation token calledAt,
      source.invocation = framesInvocation ∧ source.readAt = readAt ∧ frames = (state.framer.feed source.bytes).frames := by
  obtain ⟨events, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.Receive.invoke
    _ invocation before after received returned
  obtain ⟨handled, returnedAt, later, exactTrace, handledReturn, suffix⟩ :=
    path.returned_in_run io tree ControlEffects.Receive.invoke _ invocation before trace _ framesInvocation readAt
      events received.val after run
  have executed := (run.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _).1
  rw [continued, exactTrace] at executed
  obtain ⟨invoked, observed⟩ := path.observations io tree ControlEffects.Receive.invoke _ _ _ _ _ _ _
  obtain ⟨success, rfl, bytes, sameTrace, nextFramer⟩ := SessionCompletedReceive.frames_continue descriptor state next frames trace later handled invoked executed
  cases suffix
  have selecting := SessionOrigins.invokes_where _ _ _
    (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames) invoked ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, actual, nonempty, sameFrames, actualTrace⟩ :=
    ControlEffects.Receive.frames_invocation_source descriptor descriptor state state.control frames trace selecting
  have sameRead := (List.cons.inj (sameTrace.symm.trans actualTrace)).1
  cases sameRead
  subst frames
  rw [actualTrace] at observed
  cases observed with
  | cons read done =>
    cases done
    exact ⟨⟨bytes, nonempty, readAt, read, framesInvocation, handled, handledReturn, entered, success, nextFramer⟩, rfl, rfl, rfl⟩

private theorem exhausted_returns (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd) (frames : Array ByteArray)
    (invocation : Nat) (initial : Nat × ControlEffects.State daemonPid) (before after : world)
    (result : ControlEffects.Outcome daemonPid)
    (evaluation : InvocationLoopSource.Evaluates io tree (ControlEffects.Frames.machine descriptor frames)
      ControlEffects.Frames.invoke invocation initial before result after)
    (exhausted : frames.size ≤ initial.1) : result = .continue initial.2 ∧ before = after := by
  have absent : frames[initial.1]? = none := Array.getElem?_eq_none_iff.mpr exhausted
  cases evaluation with
  | done returned actual finished =>
    have observed := tree.observed actual
    simp only [ControlEffects.Frames.machine, absent, Program.interpret, Program.interpretFrom] at observed
    obtain ⟨same, rfl⟩ := io.pure_inv observed
    have value := congrArg Subtype.val same
    dsimp only at value
    rw [value] at finished
    exact ⟨(Sum.inl.inj finished).symm, rfl⟩
  | next returned actual continued rest =>
    have observed := tree.observed actual
    simp only [ControlEffects.Frames.machine, absent, Program.interpret, Program.interpretFrom] at observed
    obtain ⟨same, _⟩ := io.pure_inv observed
    have value := congrArg Subtype.val same
    dsimp only at value
    rw [value] at continued
    cases continued

theorem frames_return_selected_frame (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (runtime : InvocationLoopSource.Boundary io tree)
    (descriptor : Fd) (frames : Array ByteArray) (state next : ControlEffects.State daemonPid)
    (invocation : Nat) (before after : world) (bytes : ByteArray)
    (present : frames[0]? = some bytes) (bounded : frames.size ≤ 1)
    (handled : {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes (0, state) trace value})
    (returned : tree.returned invocation (ControlEffects.Frames.run descriptor state frames 0) before handled after)
    (continued : handled.val = .continue next) :
    ∃ checked : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes),
      tree.returned (tree.left (tree.left invocation)) (ControlEffects.run descriptor state bytes) before checked after ∧
      checked.val = .continue next := by
  have evaluation := runtime.returned_unfolds (ControlEffects.Frames.machine descriptor frames) ControlEffects.Frames.invoke
    invocation (0, state) before after handled returned
  rw [continued] at evaluation
  cases evaluation with
  | done returned actual finished =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.Frames.invoke _ _ _ _ returned actual
    rw [finished] at run
    simp only [ControlEffects.Frames.machine, present] at run
    cases run with
    | call selected rest =>
      dsimp only at rest
      split at rest <;> cases rest
  | next returned actual continued rest =>
    obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.Frames.invoke _ _ _ _ returned actual
    rw [continued] at run
    simp only [ControlEffects.Frames.machine, present] at run
    cases run with
    | @call _ operation callStart checked middle _ remaining outcome final callId selected tail =>
      dsimp only at tail
      generalize value : checked.val = result at tail
      cases result with
      | fatal _ => cases tail
      | «continue» control =>
        cases tail
        obtain ⟨same, rfl⟩ := exhausted_returns io tree descriptor frames _ _ _ _ _ rest bounded
        have controlEq := ControlEffects.Outcome.continue.inj same
        exact ⟨checked, selected, by rw [value, controlEq]⟩

theorem parsed_frame_returns_custody (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (bytes : ByteArray) (request : Request)
    (parsed : parseRequestBytes bytes = .ok request) (notPing : request ≠ .ping)
    (invocation : Nat) (before after : world)
    (checked : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (returned : tree.returned invocation (ControlEffects.run descriptor state bytes) before checked after)
    (continued : checked.val = .continue next) :
    ∃ custody : CustodyEffects.Checked (CustodyEffects.program descriptor state.registrations request),
      tree.returned (tree.left invocation)
        ((CustodyEffects.program descriptor state.registrations request).interpret CustodyEffects.invoke)
        before custody after ∧ custody.val = .continue next.registrations := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree ControlEffects.invoke _ invocation before after checked returned
  rw [continued] at run
  simp only [ControlEffects.frame, parsed, ControlEffects.request_is_one_dispatch descriptor state request notPing] at run
  cases run with
  | @call _ operation callStart value middle _ remaining outcome final callId first rest =>
    dsimp only at rest
    generalize valueEq : value.val = result at rest
    cases result with
    | fatal inventory => cases rest
    | «continue» inventory =>
      cases rest
      exact ⟨value, first, valueEq⟩

structure Completion (io : Side → MonadSemantics IO Settlement.ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (before after : Settlement.ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after)
    (next : ControlEffects.Receive.State native.initial.daemonPid) (finished : Settlement.ResourceState) where
  source : SessionCompletedReceive.Frames (io .server) native.serverScope.tree observed.source.descriptor
    observed.source.dispatch.state next observed.source.dispatch.before finished observed.operation observed.token observed.calledAt
  readAt : source.readAt = observed.source.dispatch.readAt
  frame : SessionCompletedFrames.Frame (io .server) native.serverScope.tree observed.source.descriptor
    (observed.source.dispatch.state.framer.feed source.bytes).frames observed.source.dispatch.state.control next.control
    source.readAt finished observed.operation observed.token observed.calledAt
  selected : frame.bytes = observed.source.dispatch.selected
  custody : CustodyEffects.Checked (CustodyEffects.program observed.source.descriptor
    observed.source.dispatch.current.registrations observed.source.dispatch.command)
  returned : native.serverScope.tree.returned (native.serverScope.tree.left observed.frameInvocation)
    ((CustodyEffects.program observed.source.descriptor observed.source.dispatch.current.registrations
      observed.source.dispatch.command).interpret CustodyEffects.invoke) observed.source.dispatch.dispatchAt custody finished
  continued : custody.val = .continue next.control.registrations

private theorem selected_operation {Op : Type → Type} (predicate : ∀ {β}, Op β → Prop)
    (program : Program Op α) (trace : List (Event Op)) (selected : InvokesWhere predicate program trace) :
    ∃ (β : Type) (operation : Op β), Invokes program trace operation ∧ predicate operation := by
  induction selected with
  | here chosen => exact ⟨_, _, .here, chosen⟩
  | step remaining ih =>
    obtain ⟨β, operation, invoked, chosen⟩ := ih
    exact ⟨β, operation, .step invoked, chosen⟩

private theorem dispatched_parses (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (request : Request) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (selected : InvokesWhere (ControlEffects.Operation.Dispatches descriptor state.registrations request)
      (ControlEffects.frame descriptor state bytes) trace) : parseRequestBytes bytes = .ok request ∧ request ≠ .ping := by
  obtain ⟨α, operation, invoked, chosen⟩ := selected_operation _ _ _ selected
  cases operation with
  | clock | send => cases chosen
  | custody actual inventory command =>
    obtain ⟨rfl, rfl, rfl⟩ := chosen
    obtain ⟨_, _, _, parsed, notPing⟩ := FrameResponseSource.frame_custody_origin actual actual state bytes
      state.registrations command trace invoked
    exact ⟨parsed, notPing⟩

theorem observed_receive_completes (io : Side → MonadSemantics IO Settlement.ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (before after : Settlement.ResourceState × Guard.Client.ProtocolState)
    (observed : SessionRequestSource.Observation io client transport native before after)
    (next : ControlEffects.Receive.State native.initial.daemonPid) (finished : Settlement.ResourceState)
    (received : CustodyEffects.Checked (ControlEffects.Receive.program observed.source.descriptor observed.source.dispatch.state))
    (returned : native.serverScope.tree.returned observed.receiveInvocation
      (ControlEffects.Receive.run observed.source.descriptor observed.source.dispatch.state)
      observed.source.dispatch.before received finished)
    (continued : received.val = .consumed next) : Nonempty (Completion io client transport native before after observed next finished) := by
  obtain ⟨source, invocationEq, readEq, framesEq⟩ := receive_path_returns_frames (io .server) native.serverScope.tree observed.source.descriptor
    observed.source.dispatch.state next observed.receiveInvocation observed.framesInvocation observed.source.dispatch.before
      observed.source.dispatch.readAt finished observed.calledAt observed.source.dispatch.frames observed.source.dispatch.receiveTrace
      observed.operation observed.token observed.receivePath observed.framesEntered received returned continued
  have present : (observed.source.dispatch.state.framer.feed source.bytes).frames[0]? = some observed.source.dispatch.selected := by
    rw [← framesEq]
    exact observed.firstFrame
  have bounded : (observed.source.dispatch.state.framer.feed source.bytes).frames.size ≤ 1 := by
    rw [← framesEq]
    exact observed.frameBound
  obtain ⟨frameValue, frameReturned, frameContinued⟩ := frames_return_selected_frame (io .server) native.serverScope.tree native.serverScope.loops
    observed.source.descriptor _ observed.source.dispatch.state.control next.control source.invocation source.readAt finished
      observed.source.dispatch.selected present bounded source.handled source.returned source.continued
  rw [invocationEq, ← observed.frameSource] at frameReturned
  have frameEntered := observed.frameEntered
  rw [observed.canonicalCurrent, observed.atRead, ← readEq] at frameEntered
  have size : (observed.source.dispatch.state.framer.feed source.bytes).frames.size = 1 := by
    have nonempty := Array.getElem?_eq_some_iff.mp present |>.1
    omega
  let frame : SessionCompletedFrames.Frame (io .server) native.serverScope.tree observed.source.descriptor
      (observed.source.dispatch.state.framer.feed source.bytes).frames observed.source.dispatch.state.control next.control
      source.readAt finished observed.operation observed.token observed.calledAt :=
    ⟨observed.source.dispatch.selected, present, size, observed.frameInvocation, frameValue, frameReturned, frameEntered, frameContinued⟩
  obtain ⟨parsed, notPing⟩ := dispatched_parses observed.source.descriptor observed.source.dispatch.current
    observed.source.dispatch.selected observed.source.dispatch.command observed.source.dispatch.dispatchTrace observed.source.dispatch.dispatching
  have parsed' := parsed
  obtain ⟨custody, custodyReturned, custodyContinued⟩ := parsed_frame_returns_custody (io .server) native.serverScope.tree observed.source.descriptor
    observed.source.dispatch.state.control next.control observed.source.dispatch.selected observed.source.dispatch.command parsed' notPing
      observed.frameInvocation source.readAt finished frameValue frameReturned frameContinued
  rw [readEq, ← observed.atRead] at custodyReturned
  have completed : ∃ custody : CustodyEffects.Checked (CustodyEffects.program observed.source.descriptor
      observed.source.dispatch.state.control.registrations observed.source.dispatch.command),
      native.serverScope.tree.returned (native.serverScope.tree.left observed.frameInvocation)
        ((CustodyEffects.program observed.source.descriptor observed.source.dispatch.state.control.registrations
          observed.source.dispatch.command).interpret CustodyEffects.invoke) observed.source.dispatch.dispatchAt custody finished ∧
        custody.val = .continue next.control.registrations := ⟨custody, custodyReturned, custodyContinued⟩
  rw [← observed.canonicalCurrent] at completed
  obtain ⟨custody, custodyReturned, custodyContinued⟩ := completed
  exact ⟨⟨source, readEq, frame, rfl, custody, custodyReturned, custodyContinued⟩⟩

end Process.SessionChosenCompletion
