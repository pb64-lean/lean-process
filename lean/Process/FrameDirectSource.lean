module

public import ProcessGuard.ControlEffects
import all ProcessGuard.ControlEffects
import all ProcessGuard.Protocol

public section

namespace Process.FrameDirectSource

open Process.Effect ProcessGuard ProcessGuard.Posix

private theorem invokes_where (wanted : ∀ {β}, Op β → Prop)
    (program : Program Op α) (trace : List (Event Op)) (operation : Op β)
    (invoked : Invokes program trace operation) (selected : wanted operation) :
    InvokesWhere wanted program trace := by
  induction invoked with
  | here => exact .here selected
  | step remaining ih => exact .step (ih selected)

def frameSend : ControlEffects.Operation daemonPid α → Prop
  | .send _ _ => True
  | _ => False

theorem parsed_request_has_no_direct_send (descriptor actual : Fd)
    (state : ControlEffects.State daemonPid) (bytes : ByteArray) (request : Request)
    (parsed : parseRequestBytes bytes = .ok request) (notPing : request ≠ .ping)
    (response : Response) (trace : List (Event (ControlEffects.Operation daemonPid))) :
    ¬ Invokes (ControlEffects.frame descriptor state bytes) trace (.send actual response) := by
  intro invoked
  have selected := invokes_where frameSend _ trace (.send actual response) invoked trivial
  simp only [ControlEffects.frame, parsed] at selected
  rw [ControlEffects.request_is_one_dispatch descriptor state request notPing] at selected
  cases selected with
  | here impossible => cases impossible
  | step remaining => cases remaining

def receiveSend (descriptor : Fd) (response : Response) :
    ControlEffects.Receive.Operation daemonPid α → Prop
  | .send actual sent => actual = descriptor ∧ sent = response
  | _ => False

theorem receive_direct_send_origin (descriptor actual : Fd)
    (state : ControlEffects.Receive.State daemonPid) (response : Response)
    (trace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (invoked : InvokesWhere (receiveSend actual response)
      (ControlEffects.Receive.program descriptor state) trace) :
    actual = descriptor ∧
      ((controlBufferSize - state.framer.pendingSize = 0 ∧ trace = []) ∨
        ∃ (bytes : ByteArray)
          (handled : {value // ∃ events,
            (ControlEffects.Frames.machine descriptor (state.framer.feed bytes).frames).Executes
              (0, state.control) events value}),
          bytes.isEmpty = false ∧ (state.framer.feed bytes).error ≠ none ∧
          (∃ control, handled.val = .continue control) ∧
          trace = [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩,
            ⟨_, .frames descriptor state.control (state.framer.feed bytes).frames, handled⟩]) := by
  unfold ControlEffects.Receive.program at invoked
  dsimp only at invoked
  split at invoked
  · rename_i full
    cases invoked with
    | here source => exact ⟨source.1.symm, .inl ⟨by simpa using full, rfl⟩⟩
    | step remaining => cases remaining
  · cases invoked with
    | here impossible => cases impossible
    | step remaining =>
      rename_i tail received
      dsimp only at remaining
      cases received with
      | error error => cases remaining
      | ok bytes =>
        dsimp only at remaining
        split at remaining
        · cases remaining
        · rename_i nonempty
          cases remaining with
          | here impossible => cases impossible
          | step afterFrames =>
            rename_i tail handled
            dsimp only at afterFrames
            split at afterFrames
            · cases afterFrames
            · rename_i control continued
              split at afterFrames
              · cases afterFrames
              all_goals
                rename_i invalid
                cases afterFrames with
                | here source =>
                  exact ⟨source.1.symm, .inr ⟨bytes, handled, Bool.eq_false_iff.mpr nonempty,
                    (by rw [invalid]; simp), ⟨control, continued⟩, rfl⟩⟩
                | step rest => cases rest

theorem receive_send_has_read_or_full_buffer (descriptor actual : Fd)
    (state : ControlEffects.Receive.State daemonPid) (response : Response)
    (trace : List (Event (ControlEffects.Receive.Operation daemonPid)))
    (invoked : Invokes (ControlEffects.Receive.program descriptor state) trace (.send actual response)) :
    actual = descriptor ∧
      ((controlBufferSize - state.framer.pendingSize = 0 ∧ trace = []) ∨
        ∃ (bytes : ByteArray)
          (handled : {value // ∃ events,
            (ControlEffects.Frames.machine descriptor (state.framer.feed bytes).frames).Executes
              (0, state.control) events value}),
          bytes.isEmpty = false ∧ (state.framer.feed bytes).error ≠ none ∧
          (∃ control, handled.val = .continue control) ∧
          trace = [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩,
            ⟨_, .frames descriptor state.control (state.framer.feed bytes).frames, handled⟩]) :=
  receive_direct_send_origin descriptor actual state response trace
    (invokes_where (receiveSend actual response) _ trace (.send actual response) invoked ⟨rfl, rfl⟩)

private theorem feed_bytes_pending_bound (bytes : List UInt8) (pending : ByteArray)
    (frames : Array ByteArray) (bounded : pending.size < controlBufferSize) :
    (Framer.feedBytes bytes pending frames).framer.pendingSize < controlBufferSize := by
  induction bytes generalizing pending frames with
  | nil => exact bounded
  | cons byte rest ih =>
    simp only [Framer.feedBytes]
    split
    · exact bounded
    · split
      · exact ih _ _ (by decide)
      · split
        · exact bounded
        · rename_i fits
          exact ih _ _ (by simpa only [ByteArray.size_push] using Nat.lt_of_not_ge fits)

theorem feed_pending_size_bound (state : Framer) (bytes : ByteArray)
    (bounded : state.pendingSize < controlBufferSize) :
    (state.feed bytes).framer.pendingSize < controlBufferSize :=
  feed_bytes_pending_bound bytes.data.toList state.pending #[] bounded

theorem delivered_pending_size_bound (bytes : ByteArray) (state : Framer)
    (frames : Array ByteArray) (delivery : Framer.Delivered Framer.empty bytes state frames) :
    state.pendingSize < controlBufferSize := by
  induction delivery with
  | empty => decide
  | chunk bytes state frames nextBytes previous valid ih =>
    exact feed_pending_size_bound state nextBytes ih

end Process.FrameDirectSource
