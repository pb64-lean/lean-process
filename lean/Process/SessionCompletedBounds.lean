module

public import Process.SessionCompletedReceive
public import Process.SessionEpochStart
import all Process.SessionEpochStart
import all Process.SessionReadBounds
import all Process.SessionRequestStream
import all Process.SessionScript
import all Process.SessionOrigins

public section

namespace Process.SessionCompletedBounds

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionClientHistory

private theorem observes_ordered (io : MonadSemantics IO world) (position : world → Nat)
    (ordered : ∀ {α} {action : IO α} {before after result}, io.execute action before result after → position before ≤ position after)
    (invoke : ∀ {α}, Op α → IO α) (before after : world) (trace : List (Event Op))
    (observed : Observes (fun first operation value last => io.execute (invoke operation) first value last) before trace after) :
    position before ≤ position after := by
  induction observed with
  | nil => exact Nat.le_refl _
  | cons ran rest ih => exact Nat.le_trans (ordered ran) ih

theorem raw_invocation_ordered (io : MonadSemantics IO world) (position : world → Nat)
    (ordered : ∀ {α} {action : IO α} {before after result}, io.execute action before result after → position before ≤ position after)
    (source : SessionScript.Script α) (target : RawOperation β) (before calledAt : world)
    (invoked : SessionOrigins.RawInvokes io source target before calledAt) : position before ≤ position calledAt := by
  induction source generalizing before with
  | pure | auxiliary => exact False.elim invoked
  | native operation => rw [invoked.2]; exact Nat.le_refl _
  | bind action next ihAction ihNext =>
    rcases invoked with first | ⟨value, middle, ran, continued⟩
    · exact ihAction _ first
    · exact Nat.le_trans (ordered ran) (ihNext value _ continued)
  | program source invoke ih =>
    obtain ⟨γ, operation, trace, enteredAt, _, observed, nested⟩ := invoked
    exact Nat.le_trans (observes_ordered io position ordered (fun operation => (invoke operation).interpret) _ _ trace observed)
      (ih operation _ nested)
  | machine source invoke initial ih =>
    obtain ⟨γ, operation, trace, enteredAt, _, observed, nested⟩ := invoked
    exact Nat.le_trans (observes_ordered io position ordered (fun operation => (invoke operation).interpret) _ _ trace observed)
      (ih operation _ nested)

theorem frames_read_precedes_call (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (entry : SessionNativeEntry.Boundary io .server)
    (treeCalls : ∀ {α β} {invocation action} {target : RawOperation β} {token before calledAt},
      tree.entered (α := α) invocation action target token before calledAt → entry.calls action target token before calledAt)
    (context : SessionEpochStart.Context io daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedReceive.Frames io tree context.descriptor state next before after operation token calledAt) :
    context.position source.readAt ≤ context.position calledAt := by
  have entered := treeCalls source.entered
  rw [← SessionScript.frames_source] at entered
  have located := SessionNativeEntry.entry_has_raw_origin io .server entry _ (SessionInterleaving.frames_only _ _ _ _)
    operation token source.readAt calledAt entered
  exact raw_invocation_ordered io context.position context.ioOrdered _ operation source.readAt calledAt located

theorem frames_at_most_one (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (context : SessionEpochStart.Context io daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedReceive.Frames io tree context.descriptor state next before after operation token calledAt)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last) :
    (state.framer.feed source.bytes).error = none ∧ (state.framer.feed source.bytes).frames.size ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid, one, _, _⟩ :=
    SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
      context.descriptor context.outputNative context.inputNative context.quiet context.silent
      context.initial state context.started before source.readAt context.empty context.sentEmpty context.receivedEmpty
      history source.bytes _ source.read context.clientSent context.clientReceived context.position context.sentMonotone
      context.receivedMonotone context.first context.last context.client context.source context.clientSentEmpty
      context.clientReceivedEmpty bounded (context.inputFifo _) (context.outputFifo _)
  exact ⟨valid, one⟩

theorem frame_matches_client_packet (io : MonadSemantics IO world)
    (tree : InvocationTreeSource.Boundary io RawOperation) (context : SessionEpochStart.Context io daemonPid)
    (state next : ControlEffects.Receive.State daemonPid) (before after : world)
    (operation : RawOperation α) (token : Nat) (calledAt : world)
    (source : SessionCompletedReceive.Frames io tree context.descriptor state next before after operation token calledAt)
    (history : ChannelEpoch.InputHistory io context.descriptor context.quiet context.initial context.started state before)
    (bounded : context.position source.readAt ≤ context.last)
    (frame : ByteArray) (member : frame ∈ (state.framer.feed source.bytes).frames) :
    ∃ (count : Nat) (present : count < context.client.length),
      frame = context.client[count].encoding.frame ∧ parseRequestBytes frame = .ok context.client[count].request ∧
      (state.framer.feed source.bytes).framer = Framer.empty ∧
      context.received context.descriptor source.readAt = requestBytes (context.client.take (count + 1)) ∧
      context.sent context.descriptor source.readAt = replyBytes (context.client.take count) := by
  obtain ⟨bytes, old, packets, count, delivered, frames, _, output, input, countBound,
    replyBound, requestBound, _, _, _, _⟩ :=
    SessionReadBounds.source_read_at_most_one io context.runtime context.sent context.received context.writes context.reads
      context.descriptor context.outputNative context.inputNative context.quiet context.silent
      context.initial state context.started before source.readAt context.empty context.sentEmpty context.receivedEmpty
      history source.bytes _ source.read context.clientSent context.clientReceived context.position context.sentMonotone
      context.receivedMonotone context.first context.last context.client context.source context.clientSentEmpty
      context.clientReceivedEmpty bounded (context.inputFifo _) (context.outputFifo _)
  have nonempty : (state.framer.feed source.bytes).frames.size ≠ 0 := by
    intro empty
    have gone := Array.eq_empty_of_size_eq_zero empty
    rw [gone] at member
    simp at member
  obtain ⟨present, oldCount, _, consumed, empty, emitted⟩ := SessionReadBounds.request_read_exhausts
    context.client packets count countBound bytes source.bytes state.framer old delivered frames requestBound replyBound nonempty
  have joined : bytes ++ source.bytes = SessionRequestStream.wire (context.client.take count ++ [context.client[count]]) := by
    simpa only [List.take_succ_eq_append_getElem present] using consumed
  have exactFrame := SessionRequestStream.current_packet_frame_parses (context.client.take count) context.client[count]
    bytes source.bytes state.framer old delivered joined
    (by simpa only [List.length_take_of_le (Nat.le_of_lt present)] using oldCount) frame member
  refine ⟨count, present, exactFrame.1, exactFrame.2, empty, ?_, output.trans emitted⟩
  rw [input, consumed]
  simp only [SessionRequestStream.wire, Channel.bytes_toList]

end Process.SessionCompletedBounds
