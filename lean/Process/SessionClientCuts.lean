module

public import Process.SessionEpochJournal
public import Process.SessionChronology
import all Process.SessionEpochJournal

public section

namespace Process.SessionClientCuts

open Process.Effect Process.SessionClientHistory Process.SessionDuplex Process.SessionInterleaving
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

/-- Chronological packet intervals derived from the actual client source. -/
inductive Packets (sent received : Nat → List UInt8) : Nat → List Packet → Nat → Prop where
  | done : Packets sent received current [] current
  | packet (value : Packet) (ordered : before ≤ middle)
      (output : sent middle = sent before ++ value.request.encode.toList)
      (input : received middle = received before ++ value.bytes)
      (rest : Packets sent received middle tail after) : Packets sent received before (value :: tail) after
  | ambient (ordered : before ≤ middle) (output : sent middle = sent before) (input : received middle = received before)
      (rest : Packets sent received middle tail after) : Packets sent received before tail after

theorem Packets.append (sent received : Nat → List UInt8) (first middle last : Nat)
    (left right : List Packet) (before : Packets sent received first left middle)
    (after : Packets sent received middle right last) : Packets sent received first (left ++ right) last := by
  induction before with
  | done => exact after
  | packet value ordered output input rest ih => exact .packet value ordered output input (ih after)
  | ambient ordered output input rest ih => exact .ambient ordered output input (ih after)

theorem Packets.journals (sent received : Nat → List UInt8) (first last : Nat) (packets : List Packet)
    (source : Packets sent received first packets last) :
    sent last = sent first ++ requestBytes packets ∧ received last = received first ++ replyBytes packets := by
  induction source with
  | done => exact ⟨by simp [requestBytes], by simp [replyBytes]⟩
  | packet value ordered output input rest ih =>
    constructor
    · simpa only [requestBytes, List.flatMap_cons, output, List.append_assoc] using ih.1
    · simpa only [replyBytes, List.flatMap_cons, input, List.append_assoc] using ih.2
  | ambient ordered output input rest ih => exact ⟨by simpa only [output] using ih.1, by simpa only [input] using ih.2⟩

theorem Packets.cut (sent received : Nat → List UInt8)
    (sentMonotone : ∀ first last, first ≤ last → (sent first).IsPrefix (sent last))
    (receivedMonotone : ∀ first last, first ≤ last → (received first).IsPrefix (received last))
    (first last cut : Nat) (packets : List Packet) (source : Packets sent received first packets last)
    (lower : first ≤ cut) (upper : cut ≤ last) :
    ∃ completed, completed ≤ packets.length ∧
      (received first ++ replyBytes (packets.take completed)).IsPrefix (received cut) ∧
      (sent cut).IsPrefix (sent first ++ requestBytes (packets.take (completed + 1))) := by
  induction source with
  | @done current =>
    have same : cut = current := by omega
    subst cut
    exact ⟨0, by omega, by simp [replyBytes], by simp [requestBytes]⟩
  | @packet before middle tail after value ordered output input rest ih =>
    by_cases passed : middle ≤ cut
    · obtain ⟨completed, bounded, consumed, produced⟩ := ih passed upper
      rw [input] at consumed
      rw [output] at produced
      refine ⟨completed + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · simpa only [List.take_succ_cons, replyBytes, List.flatMap_cons, List.append_assoc] using consumed
      · simpa only [List.take_succ_cons, requestBytes, List.flatMap_cons, List.append_assoc] using produced
    · refine ⟨0, by omega, ?_, ?_⟩
      · simpa only [List.take_zero, replyBytes, List.flatMap_nil, List.append_nil] using receivedMonotone _ _ lower
      · have available := sentMonotone cut middle (by omega)
        rw [output] at available
        simpa only [List.take_succ_cons, List.take_zero, requestBytes, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] using available
  | @ambient before middle tail after ordered output input rest ih =>
    by_cases passed : middle ≤ cut
    · obtain ⟨completed, bounded, consumed, produced⟩ := ih passed upper
      exact ⟨completed, bounded, input ▸ consumed, output ▸ produced⟩
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simpa only [List.take_zero, replyBytes, List.flatMap_nil, List.append_nil] using receivedMonotone _ _ lower
      · have available := sentMonotone cut middle (by omega)
        rw [output] at available
        exact available.trans (List.prefix_append _ _)

/-- The chronological packet history comes from original source epochs and
individual read/write journal laws; no packet agreement is a premise. -/
theorem source_packets (io : MonadSemantics IO world) (runtime : Machine.LoopBoundary io)
    (sent received : Fd → world → List UInt8)
    (writes : Channel.WriteJournalBoundary io sent) (reads : Channel.ReadJournalBoundary io received)
    (descriptor : Fd) (writeFrames : Channel.WriteFrameBoundary io (received descriptor))
    (readFrames : Channel.ReadFrameBoundary io (sent descriptor))
    (position : world → Nat) (sentAt receivedAt : Nat → List UInt8)
    (sentObserved : ∀ state, sent descriptor state = sentAt (position state))
    (receivedObserved : ∀ state, received descriptor state = receivedAt (position state))
    (ioOrdered : ∀ {α} (action : IO α) before after result,
      io.execute action before result after → position before ≤ position after)
    (interference : world → world → Prop)
    (ambient : ∀ before after, interference before after → position before ≤ position after ∧
      sent descriptor after = sent descriptor before ∧ received descriptor after = received descriptor before)
    (before after : world × ProtocolState) (count : Nat)
    (history : ReadyHistory io descriptor interference before count after) :
    ∃ packets : List Packet, packets.length = count ∧ Packets sentAt receivedAt (position before.1) packets (position after.1) := by
  induction history with
  | initial => exact ⟨[], rfl, .done⟩
  | epoch history epoch ih =>
    obtain ⟨packets, counted, prior⟩ := ih
    obtain ⟨packet, same, output, input⟩ := epoch.journals io runtime sent received writes reads descriptor _
      writeFrames readFrames _ _
    obtain ⟨writtenAt, written, read⟩ := epoch.io_sequence io descriptor _ _ _
    have ordered := Nat.le_trans (ioOrdered _ _ _ _ written) (ioOrdered _ _ _ _ read)
    rw [sentObserved _, sentObserved _] at output
    rw [receivedObserved _, receivedObserved _] at input
    refine ⟨packets ++ [packet], by simp only [List.length_append, List.length_singleton, counted], ?_⟩
    exact prior.append sentAt receivedAt _ _ _ packets [packet] (.packet packet ordered output input .done)
  | ambient history changed ih =>
    obtain ⟨packets, counted, prior⟩ := ih
    obtain ⟨ordered, output, input⟩ := ambient _ _ changed
    rw [sentObserved _, sentObserved _] at output
    rw [receivedObserved _, receivedObserved _] at input
    refine ⟨packets, counted, ?_⟩
    simpa only [List.append_nil] using prior.append sentAt receivedAt _ _ _ packets [] (.ambient ordered output input .done)

theorem Packets.fresh_cut (sent received : Nat → List UInt8)
    (sentMonotone : ∀ first last, first ≤ last → (sent first).IsPrefix (sent last))
    (receivedMonotone : ∀ first last, first ≤ last → (received first).IsPrefix (received last))
    (first last cut : Nat) (packets : List Packet) (source : Packets sent received first packets last)
    (sentEmpty : sent first = []) (receivedEmpty : received first = []) (upper : cut ≤ last) :
    ∃ completed, completed ≤ packets.length ∧
      (replyBytes (packets.take completed)).IsPrefix (received cut) ∧
      (sent cut).IsPrefix (requestBytes (packets.take (completed + 1))) := by
  by_cases lower : first ≤ cut
  · obtain ⟨completed, bounded, input, output⟩ := source.cut sent received sentMonotone receivedMonotone first last cut packets lower upper
    exact ⟨completed, bounded, by simpa only [receivedEmpty, List.nil_append] using input,
      by simpa only [sentEmpty, List.nil_append] using output⟩
  · have empty := sentMonotone cut first (by omega)
    rw [sentEmpty] at empty
    exact ⟨0, Nat.zero_le _, by simp [replyBytes], empty.trans List.nil_prefix⟩

end Process.SessionClientCuts
