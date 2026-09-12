module

public import Process.SessionCompletedReceive
import all Process.SessionScript
import all Process.SessionOrigins
import all Process.SessionInterleaving
import all Process.SessionServerOutput
import all Process.FrameResponseSource
import all Process.InvocationTreeSource
import all ProcessGuard.ControlEffects
import all ProcessGuard.CustodyEffects

public section

namespace Process.SessionCompletedResponse

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

structure Custody (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (request : Request) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world) where
  invocation : Nat
  checked : CustodyEffects.Checked (CustodyEffects.program descriptor state.registrations request)
  returned : tree.returned invocation
    ((CustodyEffects.program descriptor state.registrations request).interpret CustodyEffects.invoke)
    before checked after
  entered : tree.entered invocation
    ((CustodyEffects.program descriptor state.registrations request).interpret CustodyEffects.invoke)
    operation token before calledAt
  continued : checked.val = .continue next.registrations
  heartbeat : next.heartbeat = state.heartbeat

theorem completed_frame_has_custody (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (descriptor : Fd)
    (state next : ControlEffects.State daemonPid) (bytes : ByteArray) (request : Request)
    (parsed : parseRequestBytes bytes = .ok request) (notPing : request ≠ .ping)
    (invocation : Nat) (before after calledAt : world) (operation : RawOperation α) (token : Nat)
    (checked : CustodyEffects.Checked (ControlEffects.frame descriptor state bytes))
    (returned : tree.returned invocation (ControlEffects.run descriptor state bytes) before checked after)
    (entered : tree.entered invocation (ControlEffects.run descriptor state bytes) operation token before calledAt)
    (continued : checked.val = .continue next) :
    Nonempty (Custody io tree descriptor state next request before after operation token calledAt) := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree
    ControlEffects.invoke _ invocation before after checked returned
  rw [continued] at run
  simp only [ControlEffects.frame, parsed,
    ControlEffects.request_is_one_dispatch descriptor state request notPing] at run
  cases run with
  | @call β op callStart value middle continuation remaining outcome final callId first rest =>
    dsimp only at rest
    generalize valueEq : value.val = valueOutcome at rest
    cases valueOutcome with
    | fatal inventory => cases rest
    | «continue» inventory =>
      cases rest
      have entered' := entered
      simp only [ControlEffects.run, ControlEffects.frame, parsed,
        ControlEffects.request_is_one_dispatch descriptor state request notPing,
        Program.interpret, Program.interpretFrom] at entered'
      rcases tree.bind_entered entered' with direct | ⟨_, _, _, impossible⟩
      ·
        exact ⟨⟨tree.left invocation, value, first, direct, valueEq, rfl⟩⟩
      · exact False.elim (tree.pure_never impossible)

private theorem final_tail_empty {Op : Type → Type}
    (select : ∀ {β}, Op β → Bool) (source : Program Op α)
    (final : FrameResponseSource.FinalCalls select source)
    (earlier later : List (Event Op)) (operation : Op β) (value : β) (result : α)
    (invoked : Invokes source earlier operation) (selected : select operation = true)
    (executed : Executes source (earlier ++ ⟨_, operation, value⟩ :: later) result) : later = [] := by
  induction invoked with
  | here =>
    cases executed with
    | call executed =>
      obtain ⟨returned, same⟩ := final.1 selected value
      rw [same] at executed
      cases executed
      rfl
  | step invoked ih =>
    cases executed with
    | call executed => exact ih (final.2 _) selected executed

private def sentValue : Event (CustodyEffects.Operation daemonPid) → Bool
  | ⟨_, .send _ _, value⟩ => value.val
  | _ => false

structure ResponseSource (io : MonadSemantics IO world) (descriptor : Fd)
    (inventory next : RegistrationInventory daemonPid) (request : Request)
    (before after : world) (operation : RawOperation α) (calledAt : world) where
  response : Response
  readyAt : world
  source : SessionServerOutput.CustodyResponse io descriptor inventory next request response before after
  sender : SessionOrigins.SendOrigin io descriptor response operation readyAt calledAt

theorem completed_custody_has_response (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt →
        entry.calls action target token before calledAt)
    (descriptor : Fd) (inventory next : RegistrationInventory daemonPid) (request : Request)
    (invocation : Nat) (before after calledAt : world) (operation : RawOperation α) (token : Nat)
    (checked : CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))
    (returned : tree.returned invocation
      ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke) before checked after)
    (entered : tree.entered invocation
      ((CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke)
      operation token before calledAt)
    (continued : checked.val = .continue next) :
    Nonempty (ResponseSource io descriptor inventory next request before after operation calledAt) := by
  obtain ⟨trace, run⟩ := InvocationTreeSource.checked_returned_has_run io tree
    CustodyEffects.invoke _ invocation before after checked returned
  have executed := (run.observations io tree CustodyEffects.invoke _ _ _ _ _ _).1
  rw [continued] at executed
  obtain ⟨β, selected, value, leaf, earlier, later, selectedAt, returnedAt,
    exactTrace, invoked, observed, selectedReturn, selectedEntry, suffix⟩ :=
    run.locate_checked io tree CustodyEffects.invoke _ _ _ _ calledAt _ _ operation token entered
  have called := treeCalls selectedEntry
  change entry.calls (CustodyEffects.invoke selected) operation token selectedAt calledAt at called
  rw [← custody_operation_source] at called
  have only : SessionInterleaving.Only .server (custodyOperation selected) :=
    SessionInterleaving.custody_only descriptor inventory request selected
  have raw := SessionNativeEntry.entry_has_raw_origin io .server entry _ only operation token _ _ called
  rw [exactTrace] at executed
  cases selected with
  | register inventory group =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.register inventory group))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ raw)
  | abort inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.abort inventory token))
      (fun operation => SessionOrigins.admission_no_raw operation) _ _ _ raw)
  | signal inventory token kind =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.signal inventory token kind))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ raw)
  | release inventory token =>
    exact False.elim (SessionOrigins.NoRaw.excludes io (custodyOperation (.release inventory token))
      (fun operation => SessionOrigins.group_no_raw operation) _ _ _ raw)
  | send actual response =>
    have same := FrameResponseSource.custody_send_uses_descriptor descriptor actual inventory request response earlier invoked
    subst actual
    have noLater := final_tail_empty FrameResponseSource.custodySend _
      (FrameResponseSource.custody_sends_are_final descriptor inventory request) earlier later
      (.send descriptor response) value (.continue next) invoked rfl executed
    subst later
    cases suffix
    obtain ⟨otherResponse, sent, previous, accepted, sameTrace, _⟩ :=
      SessionServerOutput.custody_continue_trace descriptor inventory next request _ executed
    have lastEq := congrArg (fun events : List (Event (CustodyEffects.Operation daemonPid)) =>
      events.getLast?.map sentValue) sameTrace
    have success : value.val = true := by
      simpa [sentValue, accepted] using lastEq
    obtain ⟨sender⟩ := SessionOrigins.send_origin io descriptor response operation selectedAt calledAt raw
    exact ⟨⟨response, selectedAt, ⟨earlier, selectedAt, value, executed, observed,
      tree.observed selectedReturn, success⟩, sender⟩⟩

end Process.SessionCompletedResponse
