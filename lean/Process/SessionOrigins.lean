module

public import Process.SessionWriteCommit
public import Process.SessionInterleaving
public import Process.FrameResponseSource
import all Process.SessionScript
import all Process.SessionDuplex
import all Process.SessionWriteCommit
import all ProcessGuard.Posix
import all ProcessGuard.Replies
import all ProcessGuard.CustodyEffects
import all ProcessGuard.ControlEffects

public section

namespace Process.SessionOrigins

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

theorem invokes_where {Op : Type → Type} (source : Program Op α) (trace : List (Event Op)) (operation : Op β)
    (predicate : ∀ {γ}, Op γ → Prop) (invoked : Process.Effect.Invokes source trace operation)
    (wanted : predicate operation) : InvokesWhere predicate source trace := by
  induction invoked with
  | here => exact .here wanted
  | step previous ih => exact .step (ih wanted)

/-- A typed channel call in the original nested interpreters. Auxiliary IO
cannot be mistaken for a channel call merely by equating IO values. -/
def RawInvokes (io : MonadSemantics IO world) :
    Script α → RawOperation β → world → world → Prop
  | .pure _, _, _, _ | .auxiliary _, _, _, _ => False
  | .native actual, target, before, calledAt =>
      (⟨_, target⟩ : Sigma RawOperation) = ⟨_, actual⟩ ∧ before = calledAt
  | .bind action next, target, before, calledAt =>
      RawInvokes io action target before calledAt ∨
        ∃ value middle, io.execute action.interpret before value middle ∧
          RawInvokes io (next value) target middle calledAt
  | @Script.program _ Op source invoke, target, before, calledAt =>
      ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (enteredAt : world),
        Process.Effect.Invokes source trace operation ∧
        Observes (fun before operation returned after =>
          io.execute (invoke operation).interpret before returned after) before trace enteredAt ∧
        RawInvokes io (invoke operation) target enteredAt calledAt
  | @Script.machine _ Op _ source invoke initial, target, before, calledAt =>
      ∃ (γ : Type) (operation : Op γ) (trace : List (Event Op)) (enteredAt : world),
        source.Invokes initial trace operation ∧
        Observes (fun before operation returned after =>
          io.execute (invoke operation).interpret before returned after) before trace enteredAt ∧
        RawInvokes io (invoke operation) target enteredAt calledAt

theorem RawInvokes.bind_cases (io : MonadSemantics IO world)
    (action : Script α) (next : α → Script β) (target : RawOperation γ) (before calledAt : world)
    (invoked : RawInvokes io (.bind action next) target before calledAt) :
    RawInvokes io action target before calledAt ∨
      ∃ value middle, io.execute action.interpret before value middle ∧
        RawInvokes io (next value) target middle calledAt := by
  exact invoked

theorem raw_invocation_cursor (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (script : Script α) (operation : RawOperation β) (before calledAt : world)
    (invoked : RawInvokes io script operation before calledAt) :
    ∃ (residual : Script α) (resume : β → Script α),
      Script.History io script before residual calledAt ∧ Script.Awaits residual operation resume := by
  induction script generalizing β before calledAt with
  | pure | auxiliary => exact False.elim invoked
  | native actual =>
    obtain ⟨same, rfl⟩ := invoked
    obtain ⟨types, values⟩ := Sigma.mk.inj same
    cases types
    cases eq_of_heq values
    exact ⟨.native actual, Script.pure, .initial, .native actual⟩
  | bind action next ihAction ihNext =>
    rcases invoked with active | ⟨value, middle, earlier, active⟩
    · obtain ⟨residual, resume, history, selected⟩ := ihAction operation before calledAt active
      exact ⟨.bind residual next, fun value => .bind (resume value) next,
        history.bind io _ _ next _ _, .bind selected⟩
    · obtain ⟨residual, resume, history, selected⟩ := ihNext value operation middle calledAt active
      have prior := (Script.interpret_history io runtime action before middle value earlier).bind io _ _ next _ _
      exact ⟨residual, resume, (Script.History.next prior (.reduce (.bindPure value next))).append io _ _ _ _ _ _ history, selected⟩
  | program source invoke ih =>
    obtain ⟨γ, selected, trace, enteredAt, followed, earlier, nested⟩ := invoked
    obtain ⟨context, history⟩ := program_invocation_history io invoke
      (fun operation before after result executed => Script.interpret_history io runtime (invoke operation) before after result executed)
      source trace selected followed before enteredAt earlier
    obtain ⟨residual, resume, child, active⟩ := ih selected operation enteredAt calledAt nested
    exact ⟨context.plug residual, fun value => context.plug (resume value),
      history.append io _ _ _ _ _ _ (child.context io context _ _ _ _), active.context context _ _ _⟩
  | machine source invoke initial ih =>
    obtain ⟨γ, selected, trace, enteredAt, followed, earlier, nested⟩ := invoked
    obtain ⟨context, history⟩ := machine_invocation_history io source invoke
      (fun operation before after result executed => Script.interpret_history io runtime (invoke operation) before after result executed)
      initial trace selected followed before enteredAt earlier
    obtain ⟨residual, resume, child, active⟩ := ih selected operation enteredAt calledAt nested
    exact ⟨context.plug residual, fun value => context.plug (resume value),
      history.append io _ _ _ _ _ _ (child.context io context _ _ _ _), active.context context _ _ _⟩

structure WriteOrigin (io : MonadSemantics IO world) (side : Side) (descriptor : Fd) (bytes : ByteArray)
    (operation : RawOperation α) (before calledAt : world) where
  trace : List (Event WriteEffects.Operation)
  offset : Nat
  count : Nat
  writing : (WriteEffects.machine descriptor bytes).Invokes 0 trace (.write descriptor bytes offset count)
  observed : Observes (fun {α} first (operation : WriteEffects.Operation α) result last =>
    io.execute (WriteEffects.invoke operation) first result last) before trace calledAt
  same : HEq operation (RawOperation.write side descriptor bytes (USize.ofNat offset) (USize.ofNat count))

theorem write_origin (io : MonadSemantics IO world) (side : Side) (descriptor : Fd) (bytes : ByteArray)
    (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (writeScript side descriptor bytes) operation before calledAt) :
    Nonempty (WriteOrigin io side descriptor bytes operation before calledAt) := by
  unfold writeScript at invoked
  split at invoked
  · exact False.elim invoked
  · rcases invoked.bind_cases io _ _ operation before calledAt with machine | ⟨value, middle, executed, next⟩
    · obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := machine
      cases actual with
      | write actual payload offset count =>
        obtain ⟨same, rfl⟩ := nested
        obtain ⟨rfl, rfl, _, _, _⟩ := Channel.write_invocation_prefix descriptor actual bytes payload 0 offset count trace selected
        exact ⟨⟨trace, offset, count, selected, by
          simpa only [write_operation_source] using earlier, (Sigma.mk.inj same).2⟩⟩
    · exact False.elim next

private theorem send_selected (descriptor : Fd) (response : Response) (actual : Fd) (bytes : ByteArray)
    (trace : List (Event SendEffects.Operation))
    (selected : Process.Effect.Invokes (SendEffects.program descriptor response) trace (.write actual bytes)) :
    actual = descriptor ∧ trace = [] := by
  unfold SendEffects.program at selected
  split at selected
  · cases selected
  · cases selected with
    | here => exact ⟨rfl, rfl⟩
    | step rest => cases rest

structure SendOrigin (io : MonadSemantics IO world) (descriptor : Fd) (response : Response)
    (operation : RawOperation α) (before calledAt : world) where
  payload : ByteArray
  trace : List (Event SendEffects.Operation)
  sending : InvokesWhere (SendEffects.Operation.Writes descriptor payload) (SendEffects.program descriptor response) trace
  writer : WriteOrigin io .server descriptor payload operation before calledAt

theorem send_origin (io : MonadSemantics IO world) (descriptor : Fd) (response : Response)
    (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (sendScript descriptor response) operation before calledAt) :
    Nonempty (SendOrigin io descriptor response operation before calledAt) := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | write actual bytes =>
    obtain ⟨rfl, rfl⟩ := send_selected descriptor response actual bytes trace selected
    cases earlier
    obtain ⟨origin⟩ := write_origin io .server actual bytes operation before calledAt nested
    exact ⟨⟨bytes, [], invokes_where _ _ _ _ selected ⟨rfl, rfl⟩, origin⟩⟩

def NoRaw : Script α → Prop
  | .pure _ | .auxiliary _ => True
  | .native _ => False
  | .bind action next => NoRaw action ∧ ∀ result, NoRaw (next result)
  | .program _ invoke => ∀ {β} operation, NoRaw (invoke (β := β) operation)
  | .machine _ invoke _ => ∀ {β} operation, NoRaw (invoke (β := β) operation)

theorem NoRaw.excludes (io : MonadSemantics IO world) (script : Script α)
    (noRaw : NoRaw script) (operation : RawOperation β) (before calledAt : world) :
    ¬ RawInvokes io script operation before calledAt := by
  induction script generalizing β before calledAt with
  | pure | auxiliary => exact id
  | native => exact False.elim noRaw
  | bind action next ihAction ihNext =>
    intro invoked
    rcases invoked with left | ⟨value, middle, _, right⟩
    · exact ihAction noRaw.1 operation before calledAt left
    · exact ihNext value (noRaw.2 value) operation middle calledAt right
  | program source invoke ih =>
    rintro ⟨γ, selected, trace, enteredAt, _, _, nested⟩
    exact ih selected (noRaw selected) operation enteredAt calledAt nested
  | machine source invoke initial ih =>
    rintro ⟨γ, selected, trace, enteredAt, _, _, nested⟩
    exact ih selected (noRaw selected) operation enteredAt calledAt nested

theorem close_no_raw (descriptor : Fd) : NoRaw (closeScript descriptor) := by
  unfold closeScript
  split <;> trivial

theorem admission_no_raw (operation : AdmissionEffects.Operation α) : NoRaw (admissionOperation operation) := by
  cases operation with
  | «open» => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | close descriptor => exact close_no_raw descriptor

theorem group_no_raw (operation : GroupEffects.Operation α) : NoRaw (groupOperation operation) := by
  cases operation with
  | signal | probe => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | close entry => exact close_no_raw entry.leaderHandle

structure CustodyOrigin (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request)
    (operation : RawOperation α) (before calledAt : world) where
  actual : Fd
  response : Response
  readyAt : world
  trace : List (Event (CustodyEffects.Operation daemonPid))
  selected : Process.Effect.Invokes (CustodyEffects.program descriptor inventory request) trace (.send actual response)
  observed : Observes (fun {α} first (operation : CustodyEffects.Operation daemonPid α) result last =>
    io.execute (CustodyEffects.invoke operation) first result last) before trace readyAt
  sender : SendOrigin io actual response operation readyAt calledAt

theorem custody_origin (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request)
    (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (custodyScript descriptor inventory request) operation before calledAt) :
    Nonempty (CustodyOrigin io descriptor inventory request operation before calledAt) := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | register inventory group =>
    exact False.elim (NoRaw.excludes io (custodyOperation (.register inventory group))
      (fun operation => admission_no_raw operation) _ _ _ nested)
  | abort inventory token =>
    exact False.elim (NoRaw.excludes io (custodyOperation (.abort inventory token))
      (fun operation => admission_no_raw operation) _ _ _ nested)
  | signal inventory token signal =>
    exact False.elim (NoRaw.excludes io (custodyOperation (.signal inventory token signal))
      (fun operation => group_no_raw operation) _ _ _ nested)
  | release inventory token =>
    exact False.elim (NoRaw.excludes io (custodyOperation (.release inventory token))
      (fun operation => group_no_raw operation) _ _ _ nested)
  | send actual response =>
    obtain ⟨sender⟩ := send_origin io actual response operation enteredAt calledAt nested
    exact ⟨⟨actual, response, enteredAt, trace, selected, by
      simpa only [custody_operation_source] using earlier, sender⟩⟩

theorem CustodyOrigin.writer (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory : RegistrationInventory daemonPid) (request : Request)
    (operation : RawOperation α) (before calledAt : world)
    (origin : CustodyOrigin io descriptor inventory request operation before calledAt) :
    ∃ writer : SessionWriteCommit.Writer io descriptor inventory request before,
      writer.calledAt = calledAt ∧ HEq operation
        (RawOperation.write .server descriptor writer.payload (USize.ofNat writer.offset) (USize.ofNat writer.count)) := by
  have same := FrameResponseSource.custody_send_uses_descriptor descriptor origin.actual inventory request
    origin.response origin.trace origin.selected
  cases origin with
  | mk actual response readyAt trace selected observed sender =>
    dsimp only at same
    cases same
    let writer : SessionWriteCommit.Writer io descriptor inventory request before := {
      response, readyAt, calledAt, custodyTrace := trace,
      responding := invokes_where _ _ _ _ selected ⟨rfl, rfl⟩,
      executed := observed, payload := sender.payload, sendTrace := sender.trace,
      sending := sender.sending, writeTrace := sender.writer.trace,
      offset := sender.writer.offset, count := sender.writer.count,
      writing := sender.writer.writing, observed := sender.writer.observed }
    exact ⟨writer, rfl, sender.writer.same⟩

theorem clock_no_raw : NoRaw clockScript := by
  refine ⟨trivial, ?_⟩
  intro now
  dsimp only [clockScript]
  split <;> trivial

inductive ControlOrigin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (operation : RawOperation α) (before calledAt : world) where
  | direct (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid))) (readyAt : world)
      (selected : Process.Effect.Invokes (ControlEffects.frame descriptor state bytes) trace (.send descriptor response))
      (observed : Observes (fun {α} first (operation : ControlEffects.Operation daemonPid α) result last =>
        io.execute (ControlEffects.invoke operation) first result last) before trace readyAt)
      (sender : SendOrigin io descriptor response operation readyAt calledAt)
  | custody (request : Request)
      (selected : InvokesWhere (ControlEffects.Operation.Dispatches descriptor state.registrations request)
        (ControlEffects.frame descriptor state bytes) [])
      (writer : SessionWriteCommit.Writer io descriptor state.registrations request before)
      (called : writer.calledAt = calledAt)
      (same : HEq operation (RawOperation.write .server descriptor writer.payload
        (USize.ofNat writer.offset) (USize.ofNat writer.count)))

theorem control_origin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (bytes : ByteArray) (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (controlScript descriptor state bytes) operation before calledAt) :
    Nonempty (ControlOrigin io descriptor state bytes operation before calledAt) := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | clock => exact False.elim (NoRaw.excludes io clockScript clock_no_raw _ _ _ nested)
  | send actual response =>
    have same := FrameResponseSource.frame_send_uses_descriptor descriptor actual state bytes response trace selected
    cases same
    obtain ⟨sender⟩ := send_origin io descriptor response operation enteredAt calledAt nested
    exact ⟨.direct response trace enteredAt selected (by simpa only [control_operation_source] using earlier) sender⟩
  | custody actual inventory request =>
    obtain ⟨same, inventoryEq, rfl, _, _⟩ := FrameResponseSource.frame_custody_origin descriptor actual state bytes
      inventory request trace selected
    cases same
    cases inventoryEq
    cases earlier
    obtain ⟨origin⟩ := custody_origin io descriptor state.registrations request operation before calledAt nested
    obtain ⟨writer, called, same⟩ := origin.writer io descriptor state.registrations request operation before calledAt
    exact ⟨.custody request (invokes_where _ _ _ _ selected ⟨rfl, rfl, rfl⟩) writer called same⟩

structure FramesOrigin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (frames : Array ByteArray) (index : Nat) (operation : RawOperation α) (before calledAt : world) where
  trace : List (Event (ControlEffects.Frames.Operation daemonPid))
  current : ControlEffects.State daemonPid
  selected : ByteArray
  dispatchAt : world
  selecting : (ControlEffects.Frames.machine descriptor frames).Invokes (index, state) trace
    (.dispatch descriptor current selected)
  observed : Observes (fun {α} first (operation : ControlEffects.Frames.Operation daemonPid α) result last =>
    io.execute (ControlEffects.Frames.invoke operation) first result last) before trace dispatchAt
  control : ControlOrigin io descriptor current selected operation dispatchAt calledAt

theorem frames_origin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (frames : Array ByteArray) (index : Nat) (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (framesScript descriptor state frames index) operation before calledAt) :
    Nonempty (FramesOrigin io descriptor state frames index operation before calledAt) := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | dispatch actual current bytes =>
    have same := (ControlEffects.Frames.machine_dispatch_origin descriptor frames (index, state) trace
      (.dispatch actual current bytes) selected).1
    cases same
    obtain ⟨control⟩ := control_origin io descriptor current bytes operation enteredAt calledAt nested
    exact ⟨⟨trace, current, bytes, enteredAt, selected,
      by simpa only [frames_operation_source] using earlier, control⟩⟩

theorem read_origin (io : MonadSemantics IO world) (side : Side) (descriptor : Fd) (maximum : UInt32)
    (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (readScript side descriptor maximum) operation before calledAt) :
    (⟨_, operation⟩ : Sigma RawOperation) = ⟨_, RawOperation.read side descriptor maximum⟩ ∧ before = calledAt := by
  unfold readScript at invoked
  split at invoked
  · exact False.elim invoked
  · exact invoked

inductive ReceiveOrigin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid)
    (operation : RawOperation α) (before calledAt : world) where
  | read (actual : Fd) (maximum : UInt32) (trace : List (Event (ControlEffects.Receive.Operation daemonPid)))
      (selected : Process.Effect.Invokes (ControlEffects.Receive.program descriptor state) trace (.read actual maximum))
      (observed : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
        io.execute (ControlEffects.Receive.invoke operation) first result last) before trace calledAt)
      (same : (⟨_, operation⟩ : Sigma RawOperation) = ⟨_, RawOperation.read .server actual maximum⟩)
  | direct (actual : Fd) (response : Response) (trace : List (Event (ControlEffects.Receive.Operation daemonPid))) (readyAt : world)
      (selected : Process.Effect.Invokes (ControlEffects.Receive.program descriptor state) trace (.send actual response))
      (observed : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
        io.execute (ControlEffects.Receive.invoke operation) first result last) before trace readyAt)
      (sender : SendOrigin io actual response operation readyAt calledAt)
  | frames (frames : Array ByteArray) (trace : List (Event (ControlEffects.Receive.Operation daemonPid))) (readAt : world)
      (selected : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
        (ControlEffects.Receive.program descriptor state) trace)
      (observed : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
        io.execute (ControlEffects.Receive.invoke operation) first result last) before trace readAt)
      (origin : FramesOrigin io descriptor state.control frames 0 operation readAt calledAt)

theorem receive_origin (io : MonadSemantics IO world) (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid)
    (operation : RawOperation α) (before calledAt : world)
    (invoked : RawInvokes io (receiveScript descriptor state) operation before calledAt) :
    Nonempty (ReceiveOrigin io descriptor state operation before calledAt) := by
  obtain ⟨γ, actual, trace, enteredAt, selected, earlier, nested⟩ := invoked
  cases actual with
  | read actual maximum =>
    obtain ⟨same, rfl⟩ := read_origin io .server actual maximum operation enteredAt calledAt nested
    exact ⟨.read actual maximum trace selected (by simpa only [receive_operation_source] using earlier) same⟩
  | send actual response =>
    obtain ⟨sender⟩ := send_origin io actual response operation enteredAt calledAt nested
    exact ⟨.direct actual response trace enteredAt selected
      (by simpa only [receive_operation_source] using earlier) sender⟩
  | frames actual current frames =>
    have selecting := invokes_where _ _ _
      (ControlEffects.Receive.Operation.DispatchesSource actual current frames) selected ⟨rfl, rfl, rfl⟩
    obtain ⟨same, currentEq, _⟩ := ControlEffects.Receive.frames_invocation_source descriptor actual state current frames trace selecting
    cases same
    cases currentEq
    obtain ⟨origin⟩ := frames_origin io descriptor state.control frames 0 operation enteredAt calledAt nested
    exact ⟨.frames frames trace enteredAt selecting
      (by simpa only [receive_operation_source] using earlier) origin⟩

theorem frames_custody_dispatch (io : MonadSemantics IO world) (descriptor : Fd)
    (initial state : ControlEffects.Receive.State daemonPid) (started before readAt calledAt : world)
    (quiet : world → world → Prop)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial started state before)
    (operation : RawOperation α) (frames : Array ByteArray)
    (receiveTrace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (receiving : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
      (ControlEffects.Receive.program descriptor state) receiveTrace)
    (received : Observes (fun {α} first (operation : ControlEffects.Receive.Operation daemonPid α) result last =>
      io.execute (ControlEffects.Receive.invoke operation) first result last) before receiveTrace readAt)
    (origin : FramesOrigin io descriptor state.control frames 0 operation readAt calledAt)
    (request : Request)
    (selected : InvokesWhere (ControlEffects.Operation.Dispatches descriptor origin.current.registrations request)
      (ControlEffects.frame descriptor origin.current origin.selected) [])
    (writer : SessionWriteCommit.Writer io descriptor origin.current.registrations request origin.dispatchAt)
    (called : writer.calledAt = calledAt)
    (same : HEq operation (RawOperation.write .server descriptor writer.payload
      (USize.ofNat writer.offset) (USize.ofNat writer.count))) :
    ∃ dispatch : ControlObservation.RequestDispatch io descriptor initial started,
      ∃ actual : SessionWriteCommit.Writer io descriptor dispatch.current.registrations dispatch.command dispatch.dispatchAt,
        actual.calledAt = calledAt ∧ HEq operation (RawOperation.write .server descriptor actual.payload
          (USize.ofNat actual.offset) (USize.ofNat actual.count)) := by
  let dispatch : ControlObservation.RequestDispatch io descriptor initial started := {
    state, before, readAt, dispatchAt := origin.dispatchAt, quiet, history, frames,
    receiveTrace, receiving, received, frameTrace := origin.trace, current := origin.current,
    selected := origin.selected, selecting := origin.selecting, framed := origin.observed,
    command := request, dispatchTrace := [], dispatching := selected }
  exact ⟨dispatch, writer, called, same⟩

end Process.SessionOrigins
