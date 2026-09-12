module

public import Process.SessionServerOutput
public import Process.ControlObservation
import all Process.SessionServerOutput
import all ProcessGuard.ControlEffects

public section

namespace Process.SessionServerOutput

open Process.Effect ProcessGuard ProcessGuard.Posix

private theorem control_input_frame (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (observe : world → value) (native : ControlObservation.Native io observe)
    (operation : ControlEffects.Operation daemonPid α) (before after : world) (result : α)
    (executed : io.execute (ControlEffects.invoke operation) before result after) : observe after = observe before := by
  cases operation with
  | clock => exact native.clock executed
  | send descriptor response => exact ControlObservation.send_preserves io runtime observe native descriptor response _ _ result executed
  | custody descriptor inventory request =>
    exact ControlObservation.custody_preserves io runtime observe native descriptor inventory request _ _ result executed

theorem FrameResponse.preserves_input (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (observe : world → value) (native : ControlObservation.Native io observe)
    (descriptor : Fd) (state next : ControlEffects.State daemonPid) (packet : Packet) (before after : world)
    (response : FrameResponse io descriptor state next packet before after) : observe after = observe before := by
  obtain ⟨α, operation, result, earlier, atResponse, _, observed, executed, _⟩ := response
  have preceding := observes_preserves _ (fun state => observe state = observe before)
    (fun previous ran => (control_input_frame io runtime observe native _ _ _ _ ran).trans previous) rfl observed
  exact (control_input_frame io runtime observe native operation _ _ result executed).trans preceding

theorem PacketHistory.preserves_input (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (observe : world → value) (native : ControlObservation.Native io observe)
    (descriptor : Fd) (initial final : ControlEffects.State daemonPid) (packets : List Packet) (before after : world)
    (history : PacketHistory io descriptor initial before packets final after) : observe after = observe before := by
  induction history with
  | empty => rfl
  | next response rest ih =>
    exact ih.trans (response.preserves_input io runtime observe native descriptor _ _ _ _ _)

/-- The same source packet history supplies both its input bytes and its exact
frame sequence. No separate framing witness is substituted. -/
theorem InputPacketHistory.input_journal (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (journal : Fd → world → List UInt8) (reads : ControlObservation.ReadJournalBoundary io journal)
    (descriptor : Fd) (native : ControlObservation.Native io (journal descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after → journal descriptor after = journal descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world) (packets : List Packet)
    (history : InputPacketHistory io descriptor quiet initial started packets state after) :
    ∃ (bytes : ByteArray) (completed : Array ByteArray),
      Framer.Delivered initial.framer bytes state.framer completed ∧ packets.map Packet.frame = completed.toList ∧
      journal descriptor after = journal descriptor started ++ bytes.toList := by
  induction history with
  | initial => exact ⟨ByteArray.empty, #[], .empty, rfl, by simp [Channel.bytes_toList]⟩
  | interrupted previous read ih =>
    obtain ⟨bytes, frames, delivered, supplied, input⟩ := ih
    exact ⟨bytes, frames, delivered, supplied, (reads.native read).trans input⟩
  | received previous read valid nextFramer source supplied ih =>
    obtain ⟨bytes, frames, delivered, previousFrames, input⟩ := ih
    have noMore := source.preserves_input io runtime (journal descriptor) native descriptor _ _ _ _ _
    refine ⟨bytes ++ _, frames ++ _, nextFramer ▸ Framer.Delivered.chunk bytes _ frames _ delivered valid, ?_, ?_⟩
    · simp only [List.map_append, previousFrames, supplied, Array.toList_append]
    · rw [noMore, reads.native read, input, List.append_assoc]
      simp only [Channel.bytes_toList, ByteArray.data_append, Array.toList_append]
  | ambient previous activity ih =>
    obtain ⟨bytes, frames, delivered, supplied, input⟩ := ih
    exact ⟨bytes, frames, delivered, supplied, (silent _ _ activity).trans input⟩

theorem input_history_journals (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent received : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io sent)
    (reads : ControlObservation.ReadJournalBoundary io received) (descriptor : Fd)
    (outputNative : SilentNative io (sent descriptor)) (inputNative : ControlObservation.Native io (received descriptor))
    (quiet : world → world → Prop)
    (silent : ∀ before after, quiet before after →
      sent descriptor after = sent descriptor before ∧ received descriptor after = received descriptor before)
    (initial state : ControlEffects.Receive.State daemonPid) (started after : world)
    (history : ChannelEpoch.InputHistory io descriptor quiet initial started state after) :
    ∃ (bytes : ByteArray) (completed : Array ByteArray) (packets : List Packet),
      Framer.Delivered initial.framer bytes state.framer completed ∧ packets.map Packet.frame = completed.toList ∧
      InputPacketHistory io descriptor quiet initial started packets state after ∧
      sent descriptor after = sent descriptor started ++ packets.flatMap Packet.bytes ∧
      received descriptor after = received descriptor started ++ bytes.toList := by
  obtain ⟨_, _, packets, _, _, source, output⟩ := input_history_appends_packets io runtime sent writes descriptor outputNative
    quiet (fun before after observed => (silent before after observed).1) initial state started after history
  obtain ⟨bytes, completed, delivered, supplied, input⟩ := source.input_journal io runtime received reads descriptor inputNative
    quiet (fun before after observed => (silent before after observed).2) initial state started after packets
  exact ⟨bytes, completed, packets, delivered, supplied, source, output, input⟩

end Process.SessionServerOutput
