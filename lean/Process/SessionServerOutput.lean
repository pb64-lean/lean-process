module

public import Process.ControlObservation
public import Process.FrameResponseSource
import all ProcessGuard.ControlEffects
import all ProcessGuard.CustodyEffects
import all ProcessGuard.GroupEffects
import all ProcessGuard.Replies
import all Process.Channel

public section

namespace Process.SessionServerOutput

open Process.Effect ProcessGuard ProcessGuard.Posix

structure Packet where
  frame : ByteArray
  response : Response
  encoding : Response.Encoding response

def Packet.bytes (packet : Packet) : List UInt8 := packet.response.encode.toList

def custodySilent : CustodyEffects.Operation daemonPid α → Prop
  | .send _ _ => False
  | _ => True

private theorem respond_trace (descriptor : Fd) (inventory next : RegistrationInventory daemonPid)
    (response : Response) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (execution : Executes (CustodyEffects.respond descriptor inventory response) trace (.continue next)) :
    ∃ (sent : CustodyEffects.Checked (SendEffects.program descriptor response)),
      sent.val = true ∧ trace = [⟨_, .send descriptor response, sent⟩] := by
  cases execution with
  | call continued =>
    rename_i tail sent
    dsimp only at continued
    split at continued
    · rename_i sentTrue
      cases continued
      exact ⟨sent, sentTrue, rfl⟩
    · cases continued

theorem custody_continue_trace (descriptor : Fd) (inventory next : RegistrationInventory daemonPid) (request : Request)
    (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (execution : Executes (CustodyEffects.program descriptor inventory request) trace (.continue next)) :
    ∃ (response : Response) (sent : CustodyEffects.Checked (SendEffects.program descriptor response))
      (earlier : List (Event (CustodyEffects.Operation daemonPid))),
      sent.val = true ∧ trace = earlier ++ [⟨_, .send descriptor response, sent⟩] ∧
      ∀ event ∈ earlier, custodySilent event.operation := by
  have direct : ∀ inventory response trace,
      Executes (CustodyEffects.respond descriptor inventory response) trace (.continue next) →
      ∃ (response : Response) (sent : CustodyEffects.Checked (SendEffects.program descriptor response))
        (earlier : List (Event (CustodyEffects.Operation daemonPid))),
        sent.val = true ∧ trace = earlier ++ [⟨_, .send descriptor response, sent⟩] ∧
        ∀ event ∈ earlier, custodySilent event.operation := by
    intro inventory response trace executed
    obtain ⟨sent, success, same⟩ := respond_trace descriptor inventory next response trace executed
    exact ⟨response, sent, [], success, same, by simp⟩
  have preceded : ∀ {α} (operation : CustodyEffects.Operation daemonPid α) (result : α) inventory response trace,
      custodySilent operation → Executes (CustodyEffects.respond descriptor inventory response) trace (.continue next) →
      ∃ (response : Response) (sent : CustodyEffects.Checked (SendEffects.program descriptor response))
        (earlier : List (Event (CustodyEffects.Operation daemonPid))),
        sent.val = true ∧ (⟨α, operation, result⟩ :: trace) = earlier ++ [⟨_, .send descriptor response, sent⟩] ∧
        ∀ event ∈ earlier, custodySilent event.operation := by
    intro α operation result inventory response trace silent executed
    obtain ⟨sent, success, same⟩ := respond_trace descriptor inventory next response trace executed
    exact ⟨response, sent, [⟨α, operation, result⟩], success, by simp only [same, List.cons_append, List.nil_append],
      by intro event member; cases List.mem_singleton.mp member; exact silent⟩
  cases request with
  | ping => cases execution
  | register group =>
    cases execution with
    | call continued =>
      rename_i tail result
      dsimp only at continued
      generalize selected : result.val = outcome at continued
      cases outcome <;> exact preceded _ result _ _ tail trivial continued
  | confirm token =>
    simp only [CustodyEffects.program] at execution
    split at execution <;> exact direct _ _ trace execution
  | abort token =>
    cases execution with
    | call continued =>
      rename_i tail result
      dsimp only at continued
      generalize selected : result.val = outcome at continued
      cases outcome <;> first | exact preceded _ result _ _ tail trivial continued | cases continued
  | signal token kind =>
    cases execution with
    | call continued =>
      rename_i tail result
      dsimp only at continued
      generalize selected : result.val = outcome at continued
      cases outcome with
      | error error => exact preceded _ result _ _ tail trivial continued
      | ok ignored => cases ignored; exact preceded _ result _ _ tail trivial continued
  | release token =>
    cases execution with
    | call continued =>
      rename_i tail result
      dsimp only at continued
      generalize selected : result.val = outcome at continued
      cases outcome <;> first | exact preceded _ result _ _ tail trivial continued | cases continued

structure SilentNative (io : MonadSemantics IO world) (observe : world → value) : Prop where
  pidfd : ∀ {α} {operation : PidfdEffects.Operation α} {before after result},
    io.execute (PidfdEffects.invoke operation) before result after → observe after = observe before
  close : ∀ {descriptor before after result}, io.execute (Posix.close descriptor) before result after → observe after = observe before
  clock : ∀ {before after result}, io.execute Posix.monotonicMilliseconds before result after → observe after = observe before
  read : ∀ {descriptor count before after result}, io.execute (Posix.read descriptor count) before result after → observe after = observe before

theorem custody_silent_frame (io : MonadSemantics IO world) (observe : world → value)
    (native : SilentNative io observe) (operation : CustodyEffects.Operation daemonPid α)
    (silent : custodySilent operation) (before after : world) (result : α)
    (execution : io.execute (CustodyEffects.invoke operation) before result after) : observe after = observe before := by
  have admission : ∀ {α} (operation : AdmissionEffects.Operation α) first last returned,
      io.execute (AdmissionEffects.invoke operation) first returned last → observe last = observe first := by
    intro α operation first last returned ran
    cases operation with
    | «open» group => exact ControlObservation.program_value_preserves io observe _ PidfdEffects.invoke native.pidfd _ _ _ ran
    | close descriptor => exact native.close ran
  have group : ∀ {α} (operation : GroupEffects.Operation α) first last returned,
      io.execute (GroupEffects.invoke operation) first returned last → observe last = observe first := by
    intro α operation first last returned ran
    cases operation with
    | signal entry kind => exact ControlObservation.program_value_preserves io observe _ PidfdEffects.invoke native.pidfd _ _ _ ran
    | probe entry => exact ControlObservation.program_value_preserves io observe _ PidfdEffects.invoke native.pidfd _ _ _ ran
    | close entry => exact native.close ran
  cases operation with
  | send descriptor response => cases silent
  | register inventory target =>
    exact ControlObservation.program_preserves io observe _ AdmissionEffects.invoke (fun {α} {operation} {first last returned} => admission operation first last returned)
      _ _ _ execution
  | abort inventory token =>
    exact ControlObservation.program_preserves io observe _ AdmissionEffects.invoke (fun {α} {operation} {first last returned} => admission operation first last returned)
      _ _ _ execution
  | signal inventory token kind =>
    exact ControlObservation.program_preserves io observe _ GroupEffects.invoke (fun {α} {operation} {first last returned} => group operation first last returned)
      _ _ _ execution
  | release inventory token =>
    exact ControlObservation.program_preserves io observe _ GroupEffects.invoke (fun {α} {operation} {first last returned} => group operation first last returned)
      _ _ _ execution

theorem send_appends_packet (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (native : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (response : Response) (before after : world)
    (sent : CustodyEffects.Checked (SendEffects.program descriptor response)) (success : sent.val = true)
    (execution : io.execute ((SendEffects.program descriptor response).interpret SendEffects.invoke) before sent after) :
    Nonempty (Response.Encoding response) ∧ journal descriptor after = journal descriptor before ++ response.encode.toList := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => io.execute (SendEffects.invoke operation) first result last)
    SendEffects.invoke (fun ran => ran) _ before after sent execution
  obtain ⟨encoding, same⟩ := SendEffects.success_encoded descriptor response trace (success ▸ followed)
  subst trace
  cases observed with
  | cons written done =>
    cases done
    exact ⟨⟨encoding⟩, encoding.property.1 ▸ Channel.writeAll_io_appends_journal io runtime journal native descriptor encoding.val _ _ written⟩

def CustodyResponse (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory next : RegistrationInventory daemonPid) (request : Request) (response : Response)
    (before after : world) : Prop :=
  ∃ (earlier : List (Event (CustodyEffects.Operation daemonPid))) (atSend : world)
    (sent : CustodyEffects.Checked (SendEffects.program descriptor response)),
    Executes (CustodyEffects.program descriptor inventory request)
      (earlier ++ [⟨_, .send descriptor response, sent⟩]) (.continue next) ∧
    Observes (fun first operation result last => io.execute (CustodyEffects.invoke operation) first result last) before earlier atSend ∧
    io.execute ((SendEffects.program descriptor response).interpret SendEffects.invoke) atSend sent after ∧ sent.val = true

private theorem silent_observations_preserve (io : MonadSemantics IO world) (observe : world → value)
    (native : SilentNative io observe) (trace : List (Event (CustodyEffects.Operation daemonPid)))
    (silent : ∀ event ∈ trace, custodySilent event.operation) (before after : world)
    (observed : Observes (fun first operation result last => io.execute (CustodyEffects.invoke operation) first result last) before trace after) :
    observe after = observe before := by
  induction trace generalizing before with
  | nil => cases observed; rfl
  | cons event tail ih =>
    cases observed with
    | cons called rest =>
      rename_i α operation result middle
      have first := custody_silent_frame io observe native operation (silent ⟨α, operation, result⟩ (by simp)) _ _ result called
      exact (ih (fun event member => silent event (by simp [member])) _ rest).trans first

theorem custody_appends_packet (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (inventory next : RegistrationInventory daemonPid) (request : Request) (before after : world)
    (returned : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request)) (success : returned.val = .continue next)
    (execution : io.execute ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke) before returned after) :
    ∃ response, Nonempty (Response.Encoding response) ∧
      CustodyResponse io descriptor inventory next request response before after ∧
      journal descriptor after = journal descriptor before ++ response.encode.toList := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => io.execute (CustodyEffects.invoke operation) first result last)
    CustodyEffects.invoke (fun ran => ran) _ before after returned execution
  rw [success] at followed
  obtain ⟨response, sent, earlier, accepted, same, silent⟩ := custody_continue_trace descriptor inventory next request trace followed
  rw [same] at observed followed
  obtain ⟨atSend, preceding, sentTrace⟩ := observed.split
  have unchanged := silent_observations_preserve io (journal descriptor) native earlier silent before atSend preceding
  cases sentTrace with
  | cons sentIO done =>
    cases done
    obtain ⟨encoding, emitted⟩ := send_appends_packet io runtime journal writes descriptor response _ _ sent accepted sentIO
    exact ⟨response, encoding, ⟨earlier, atSend, sent, followed, preceding, sentIO, accepted⟩, by rw [emitted, unchanged]⟩

def controlSilent : ControlEffects.Operation daemonPid α → Prop
  | .clock => True
  | _ => False

def ControlContinues (descriptor : Fd) : (operation : ControlEffects.Operation daemonPid α) → α → Prop
  | .send actual _, sent => actual = descriptor ∧ sent.val = true
  | .custody actual _ _, returned => actual = descriptor ∧ ∃ next, returned.val = .continue next
  | .clock, _ => False

theorem frame_continue_trace (descriptor : Fd) (state next : ControlEffects.State daemonPid)
    (bytes : ByteArray) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (execution : Executes (ControlEffects.frame descriptor state bytes) trace (.continue next)) :
    ∃ (α : Type) (operation : ControlEffects.Operation daemonPid α) (result : α)
      (earlier : List (Event (ControlEffects.Operation daemonPid))),
      ControlContinues descriptor operation result ∧ trace = earlier ++ [⟨α, operation, result⟩] ∧
      ∀ event ∈ earlier, controlSilent event.operation := by
  have sendTrace : ∀ state response trace,
      Executes (ControlEffects.respond descriptor state response) trace (.continue next) →
      ∃ (sent : CustodyEffects.Checked (SendEffects.program descriptor response)),
        sent.val = true ∧ trace = [⟨_, .send descriptor response, sent⟩] := by
    intro state response trace executed
    cases executed with
    | call continued =>
      rename_i tail sent
      dsimp only at continued
      split at continued
      · rename_i accepted
        cases continued
        exact ⟨sent, accepted, rfl⟩
      · cases continued
  unfold ControlEffects.frame at execution
  split at execution
  · obtain ⟨sent, accepted, same⟩ := sendTrace _ _ _ execution
    exact ⟨_, .send descriptor _, sent, [], ⟨rfl, accepted⟩, same, by simp⟩
  · rename_i command parsed
    cases command
    case ping =>
      cases execution with
      | call continued =>
        rename_i tail observed
        dsimp only at continued
        cases observed with
        | error error => cases continued
        | ok now =>
          dsimp only at continued
          split at continued
          · cases continued
          · cases continued with
            | call finished =>
              rename_i tail sent
              dsimp only at finished
              split at finished
              · rename_i accepted
                cases finished
                exact ⟨_, .send descriptor .ok, sent, [⟨_, .clock, .ok now⟩], ⟨rfl, accepted⟩, rfl,
                  by intro event member; cases List.mem_singleton.mp member; trivial⟩
              · cases finished
    all_goals
      cases execution with
      | call continued =>
        rename_i tail returned
        dsimp only at continued
        generalize selected : returned.val = outcome at continued
        cases outcome with
        | fatal inventory => cases continued
        | «continue» inventory =>
          cases continued
          exact ⟨_, .custody descriptor _ _, returned, [], ⟨rfl, inventory, selected⟩, rfl, by simp⟩

def ResponseStep (io : MonadSemantics IO world) (descriptor : Fd) (response : Response) :
    {α : Type} → world → ControlEffects.Operation daemonPid α → α → world → Prop
  | _, _, .send actual actualResponse, sent, _ => actual = descriptor ∧ actualResponse = response ∧ sent.val = true
  | _, before, .custody actual inventory request, returned, after =>
      actual = descriptor ∧ ∃ next, returned.val = .continue next ∧ CustodyResponse io descriptor inventory next request response before after
  | _, _, .clock, _, _ => False

def FrameResponse (io : MonadSemantics IO world) (descriptor : Fd) (state next : ControlEffects.State daemonPid)
    (packet : Packet) (before after : world) : Prop :=
  ∃ (α : Type) (operation : ControlEffects.Operation daemonPid α) (result : α)
    (earlier : List (Event (ControlEffects.Operation daemonPid))) (atResponse : world),
    Executes (ControlEffects.frame descriptor state packet.frame) (earlier ++ [⟨α, operation, result⟩]) (.continue next) ∧
    Observes (fun first operation value last => io.execute (ControlEffects.invoke operation) first value last) before earlier atResponse ∧
    io.execute (ControlEffects.invoke operation) atResponse result after ∧
    ResponseStep io descriptor packet.response atResponse operation result after

private theorem control_silent_preserves (io : MonadSemantics IO world) (observe : world → value)
    (native : SilentNative io observe) (trace : List (Event (ControlEffects.Operation daemonPid)))
    (silent : ∀ event ∈ trace, controlSilent event.operation) (before after : world)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.invoke operation) first result last) before trace after) :
    observe after = observe before := by
  induction trace generalizing before with
  | nil => cases observed; rfl
  | cons event tail ih =>
    cases observed with
    | cons called rest =>
      rename_i α operation result middle
      have firstSilent := silent ⟨α, operation, result⟩ (by simp)
      have first : observe middle = observe before := by
        cases operation with
        | clock => exact native.clock called
        | send descriptor response => cases firstSilent
        | custody descriptor inventory request => cases firstSilent
      exact (ih (fun event member => silent event (by simp [member])) _ rest).trans first

theorem frame_appends_packet (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (state next : ControlEffects.State daemonPid) (bytes : ByteArray) (before after : world)
    (returned : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes)) (success : returned.val = .continue next)
    (execution : io.execute (ControlEffects.run descriptor state bytes) before returned after) :
    ∃ packet, packet.frame = bytes ∧ FrameResponse io descriptor state next packet before after ∧
      journal descriptor after = journal descriptor before ++ packet.bytes := by
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => io.execute (ControlEffects.invoke operation) first result last)
    ControlEffects.invoke (fun ran => ran) _ before after returned execution
  rw [success] at followed
  obtain ⟨α, operation, result, earlier, continues, same, silent⟩ := frame_continue_trace descriptor state next bytes trace followed
  rw [same] at observed followed
  obtain ⟨atResponse, preceding, responseTrace⟩ := observed.split
  have unchanged := control_silent_preserves io (journal descriptor) native earlier silent before atResponse preceding
  cases responseTrace with
  | cons responded done =>
    cases done
    cases operation with
    | clock => cases continues
    | send actual response =>
      obtain ⟨sameDescriptor, accepted⟩ := continues
      cases sameDescriptor
      obtain ⟨encoding, emitted⟩ := send_appends_packet io runtime journal writes descriptor response _ _ result accepted responded
      obtain ⟨encoding⟩ := encoding
      exact ⟨⟨bytes, response, encoding⟩, rfl, ⟨_, .send descriptor response, result, earlier, atResponse,
        followed, preceding, responded, rfl, rfl, accepted⟩, by simpa only [Packet.bytes, unchanged] using emitted⟩
    | custody actual inventory request =>
      obtain ⟨sameDescriptor, nextInventory, accepted⟩ := continues
      cases sameDescriptor
      obtain ⟨response, encoding, source, emitted⟩ := custody_appends_packet io runtime journal writes descriptor native inventory nextInventory
        request _ _ result accepted responded
      obtain ⟨encoding⟩ := encoding
      exact ⟨⟨bytes, response, encoding⟩, rfl, ⟨_, .custody descriptor inventory request, result, earlier, atResponse,
        followed, preceding, responded, rfl, nextInventory, accepted, source⟩, by simpa only [Packet.bytes, unchanged] using emitted⟩

inductive PacketHistory (io : MonadSemantics IO world) (descriptor : Fd) :
    ControlEffects.State daemonPid → world → List Packet → ControlEffects.State daemonPid → world → Prop where
  | empty : PacketHistory io descriptor state before [] state before
  | next : FrameResponse io descriptor first middle packet before atNext →
      PacketHistory io descriptor middle atNext packets last after →
      PacketHistory io descriptor first before (packet :: packets) last after

private theorem frames_step_done (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × ControlEffects.State daemonPid) (next : ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (executed : Executes ((ControlEffects.Frames.machine descriptor frames).step initial) trace (.inl (.continue next))) :
    trace = [] ∧ next = initial.2 ∧ frames[initial.1]? = none := by
  simp only [ControlEffects.Frames.machine] at executed
  split at executed
  · rename_i absent
    cases executed
    exact ⟨rfl, rfl, absent⟩
  · cases executed with
    | call finished =>
      dsimp only at finished
      split at finished <;> cases finished

private theorem frames_step_next (descriptor : Fd) (frames : Array ByteArray)
    (initial next : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (executed : Executes ((ControlEffects.Frames.machine descriptor frames).step initial) trace (.inr next)) :
    ∃ (bytes : ByteArray) (returned : CustodyEffects.Checked (ControlEffects.frame descriptor initial.2 bytes)),
      frames[initial.1]? = some bytes ∧ next.1 = initial.1 + 1 ∧ returned.val = .continue next.2 ∧
      trace = [⟨_, .dispatch descriptor initial.2 bytes, returned⟩] := by
  simp only [ControlEffects.Frames.machine] at executed
  split at executed
  · cases executed
  · rename_i bytes present
    cases executed with
    | call finished =>
      rename_i tail returned
      dsimp only at finished
      split at finished
      · cases finished
      · rename_i continued
        cases finished
        exact ⟨bytes, returned, present, rfl, continued, rfl⟩

theorem frames_trace_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (frames : Array ByteArray) (initial : Nat × ControlEffects.State daemonPid) (next : ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid))) (before after : world)
    (executed : (ControlEffects.Frames.machine descriptor frames).Executes initial trace (.continue next))
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last) before trace after) :
    ∃ packets, packets.map Packet.frame = frames.toList.drop initial.1 ∧
      PacketHistory io descriptor initial.2 before packets next after ∧
      journal descriptor after = journal descriptor before ++ packets.flatMap Packet.bytes := by
  generalize resultEq : (ControlEffects.Outcome.continue next) = outcome at executed
  induction executed generalizing before after with
  | done finished =>
    rw [← resultEq] at finished
    obtain ⟨same, state, absent⟩ := frames_step_done descriptor frames _ _ _ finished
    subst same
    cases observed
    subst state
    exact ⟨[], by symm; apply List.drop_eq_nil_of_le; simpa only [Array.length_toList] using (Array.getElem?_eq_none_iff.mp absent),
      .empty, by simp⟩
  | next finished remaining ih =>
    obtain ⟨bytes, returned, present, index, continued, same⟩ := frames_step_next descriptor frames _ _ _ finished
    obtain ⟨middle, first, rest⟩ := observed.split
    rw [same] at first
    cases first with
    | cons ran done =>
      cases done
      obtain ⟨packet, sameFrame, source, emitted⟩ := frame_appends_packet io runtime journal writes descriptor native _ _ bytes _ _ returned continued ran
      obtain ⟨packets, sameFrames, sources, output⟩ := ih _ _ rest resultEq
      refine ⟨packet :: packets, ?_, .next source sources, ?_⟩
      · simp only [List.map_cons, sameFrame, sameFrames, index]
        obtain ⟨bound, sameElement⟩ := List.getElem_of_getElem? (l := frames.toList) (by simpa only [Array.getElem?_toList] using present)
        rw [List.drop_eq_getElem_cons bound, sameElement]
      · simp only [List.flatMap_cons]
        rw [output, emitted, List.append_assoc]

theorem frames_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (frames : Array ByteArray) (index : Nat) (initial next : ControlEffects.State daemonPid) (before after : world)
    (returned : {value // ∃ trace, (ControlEffects.Frames.machine descriptor frames).Executes (index, initial) trace value})
    (success : returned.val = .continue next)
    (execution : io.execute (ControlEffects.Frames.run descriptor initial frames index) before returned after) :
    ∃ packets, packets.map Packet.frame = frames.toList.drop index ∧
      PacketHistory io descriptor initial before packets next after ∧
      journal descriptor after = journal descriptor before ++ packets.flatMap Packet.bytes := by
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last)
    _ ControlEffects.Frames.invoke (fun ran => ran) (index, initial) before after returned execution
  exact frames_trace_appends_packets io runtime journal writes descriptor native frames (index, initial) next trace before after
    (success ▸ followed) observed

def SelectedFrame (descriptor : Fd) (frames : Array ByteArray) (index : Nat) (current : ControlEffects.State daemonPid) :
    ControlEffects.Frames.Operation daemonPid α → Prop
  | .dispatch actual state bytes => actual = descriptor ∧ state = current ∧ frames[index]? = some bytes

theorem frames_prefix_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (frames : Array ByteArray) (initial : Nat × ControlEffects.State daemonPid)
    (trace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (operation : ControlEffects.Frames.Operation daemonPid α) (before after : world)
    (invoked : (ControlEffects.Frames.machine descriptor frames).Invokes initial trace operation)
    (observed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last) before trace after) :
    ∃ (packets : List Packet) (current : ControlEffects.State daemonPid),
      packets.map Packet.frame = (frames.toList.drop initial.1).take packets.length ∧
      SelectedFrame descriptor frames (initial.1 + packets.length) current operation ∧
      PacketHistory io descriptor initial.2 before packets current after ∧
      journal descriptor after = journal descriptor before ++ packets.flatMap Packet.bytes := by
  induction invoked generalizing before after with
  | here called =>
    simp only [ControlEffects.Frames.machine] at called
    split at called
    · cases called
    · rename_i bytes present
      cases called with
      | here =>
        cases observed
        exact ⟨[], _, by simp, ⟨rfl, rfl, by simpa using present⟩, .empty, by simp⟩
      | step remaining => cases remaining
  | next finished remaining ih =>
    obtain ⟨bytes, returned, present, index, continued, same⟩ := frames_step_next descriptor frames _ _ _ finished
    obtain ⟨middle, first, rest⟩ := observed.split
    rw [same] at first
    cases first with
    | cons ran done =>
      cases done
      obtain ⟨packet, sameFrame, source, emitted⟩ := frame_appends_packet io runtime journal writes descriptor native _ _ bytes _ _ returned continued ran
      obtain ⟨packets, current, sameFrames, selected, sources, output⟩ := ih _ _ rest
      refine ⟨packet :: packets, current, ?_, ?_, .next source sources, ?_⟩
      · simp only [List.map_cons, sameFrame, sameFrames, index, List.length_cons]
        obtain ⟨bound, sameElement⟩ := List.getElem_of_getElem? (l := frames.toList) (by simpa only [Array.getElem?_toList] using present)
        rw [List.drop_eq_getElem_cons bound, sameElement, List.take_succ_cons]
      · simpa only [List.length_cons, index, Nat.add_assoc, Nat.add_comm 1] using selected
      · simp only [List.flatMap_cons]
        rw [output, emitted, List.append_assoc]

inductive InputPacketHistory (io : MonadSemantics IO world) (descriptor : Fd) (quiet : world → world → Prop)
    (initial : ControlEffects.Receive.State daemonPid) (started : world) :
    List Packet → ControlEffects.Receive.State daemonPid → world → Prop where
  | initial : InputPacketHistory io descriptor quiet initial started [] initial started
  | interrupted : InputPacketHistory io descriptor quiet initial started packets state before →
      io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)))
        before (.error Errno.interrupted) after →
      InputPacketHistory io descriptor quiet initial started packets state after
  | received : InputPacketHistory io descriptor quiet initial started previous state before →
      io.execute (Posix.read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize))) before (.ok bytes) readAt →
      (state.framer.feed bytes).error = none → next.framer = (state.framer.feed bytes).framer →
      PacketHistory io descriptor state.control readAt packets next.control after →
      packets.map Packet.frame = (state.framer.feed bytes).frames.toList →
      InputPacketHistory io descriptor quiet initial started (previous ++ packets) next after
  | ambient : InputPacketHistory io descriptor quiet initial started packets state before → quiet before after →
      InputPacketHistory io descriptor quiet initial started packets state after

theorem input_history_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after → journal descriptor after = journal descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial started state after) :
    ∃ (bytes : ByteArray) (completed : Array ByteArray) (packets : List Packet),
      Framer.Delivered initial.framer bytes state.framer completed ∧ packets.map Packet.frame = completed.toList ∧
      InputPacketHistory io descriptor quiet initial started packets state after ∧
      journal descriptor after = journal descriptor started ++ packets.flatMap Packet.bytes := by
  induction history with
  | initial => exact ⟨ByteArray.empty, #[], [], .empty, rfl, .initial, by simp⟩
  | consumed returned previous ran success ih =>
    obtain ⟨bytes, completed, previousPackets, delivered, previousFrames, previousSources, previousOutput⟩ := ih
    rcases ChannelEpoch.receive_io_framing io descriptor _ _ _ _ returned success ran with
      ⟨same, interrupted⟩ | ⟨chunk, readAt, handled, nonempty, valid, nextFrame, handledResult, read, dispatched⟩
    · cases same
      exact ⟨bytes, completed, previousPackets, delivered, previousFrames, .interrupted previousSources interrupted,
        (native.read interrupted).trans previousOutput⟩
    · obtain ⟨packets, supplied, sources, emitted⟩ := frames_appends_packets io runtime journal writes descriptor native _ 0 _ _ _ _
        handled handledResult dispatched
      simp only [List.drop_zero] at supplied
      refine ⟨bytes ++ chunk, completed ++ _, previousPackets ++ packets,
        nextFrame ▸ Framer.Delivered.chunk bytes _ completed chunk delivered valid,
        ?_, .received previousSources read valid nextFrame sources supplied, ?_⟩
      · simp only [List.map_append, previousFrames, supplied, Array.toList_append]
      · rw [emitted, native.read read, previousOutput]
        simp only [List.flatMap_append, List.append_assoc]
  | ambient previous activity ih =>
    obtain ⟨bytes, completed, packets, delivered, frames, sources, output⟩ := ih
    exact ⟨bytes, completed, packets, delivered, frames, .ambient sources activity, (silent _ _ activity).trans output⟩

theorem receive_history_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ChannelEpoch.ReceiveHistory io descriptor initial started state after) :
    ∃ (bytes : ByteArray) (completed : Array ByteArray) (packets : List Packet),
      Framer.Delivered initial.framer bytes state.framer completed ∧ packets.map Packet.frame = completed.toList ∧
      InputPacketHistory io descriptor Eq initial started packets state after ∧
      journal descriptor after = journal descriptor started ++ packets.flatMap Packet.bytes :=
  input_history_appends_packets io runtime journal writes descriptor native Eq (fun _ _ same => congrArg _ same.symm)
    initial state started after (history.with_ambient io descriptor Eq initial state started after)

theorem dispatch_prefix_appends_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io journal)
    (descriptor : Fd) (native : SilentNative io (journal descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after → journal descriptor after = journal descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started before readAt dispatchAt : world)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial started state before)
    (frames : Array ByteArray) (receiveTrace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (receiving : InvokesWhere (ControlEffects.Receive.Operation.DispatchesSource descriptor state.control frames)
      (ControlEffects.Receive.program descriptor state) receiveTrace)
    (received : Observes (fun first operation result last => io.execute (ControlEffects.Receive.invoke operation) first result last)
      before receiveTrace readAt)
    (frameTrace : List (Event (ControlEffects.Frames.Operation daemonPid)))
    (current : ControlEffects.State daemonPid) (selected : ByteArray)
    (selecting : (ControlEffects.Frames.machine descriptor frames).Invokes (0, state.control) frameTrace (.dispatch descriptor current selected))
    (framed : Observes (fun first operation result last => io.execute (ControlEffects.Frames.invoke operation) first result last)
      readAt frameTrace dispatchAt) :
    ∃ (bytes chunk : ByteArray) (completed : Array ByteArray) (previous packets : List Packet),
      Framer.Delivered initial.framer bytes state.framer completed ∧ previous.map Packet.frame = completed.toList ∧
      frames = (state.framer.feed chunk).frames ∧ packets.map Packet.frame = frames.toList.take packets.length ∧
      frames[packets.length]? = some selected ∧
      InputPacketHistory io descriptor quiet initial started previous state before ∧
      PacketHistory io descriptor state.control readAt packets current dispatchAt ∧
      journal descriptor dispatchAt = journal descriptor started ++ (previous ++ packets).flatMap Packet.bytes := by
  obtain ⟨bytes, completed, previous, delivered, previousFrames, previousSource, previousOutput⟩ :=
    input_history_appends_packets io runtime journal writes descriptor native quiet silent initial state started before history
  obtain ⟨_, _, chunk, _, framesEq, traceEq⟩ := ControlEffects.Receive.frames_invocation_source descriptor descriptor state state.control
    frames receiveTrace receiving
  have readSilent : journal descriptor readAt = journal descriptor before := by
    rw [traceEq] at received
    cases received with
    | cons read done => cases done; exact native.read read
  obtain ⟨packets, actual, packetFrames, actualSelection, packetSource, output⟩ :=
    frames_prefix_appends_packets io runtime journal writes descriptor native frames (0, state.control) frameTrace
      (.dispatch descriptor current selected) readAt dispatchAt selecting framed
  obtain ⟨_, sameCurrent, selectedFrame⟩ := actualSelection
  cases sameCurrent
  refine ⟨bytes, chunk, completed, previous, packets, delivered, previousFrames, framesEq, ?_, ?_,
    previousSource, packetSource, ?_⟩
  · simpa only [List.drop_zero] using packetFrames
  · simpa only [Nat.zero_add] using selectedFrame
  · rw [output, readSilent, previousOutput]
    simp only [List.flatMap_append, List.append_assoc]

end Process.SessionServerOutput
