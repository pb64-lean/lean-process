module

public import Process.SessionClientCuts
import all Process.SessionClientHistory
import all Process.SessionEpochJournal
import all Process.SessionSource

public section

namespace Process.SessionBodySource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client
open Process.SourceHistory Process.SessionSource Process.SessionClientHistory

/-- An actual checked body and its initialized private-cell history supply the
complete packet history used to locate the native response writer. -/
theorem initialized_body_has_packets (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (allocation : Memory.AllocationBoundary ProtocolState world io memory)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT ProtocolState IO) memory.atomic)
    (failures : PrefixCatchBoundary (Std.AtomicT ProtocolState IO) memory.atomic partialMemory.atomic exceptions)
    (client : Client) (descriptor : Fd) (allocated initialized : world)
    (created : io.execute (Client.ofDescriptor descriptor) allocated client initialized)
    (interference : world → world → Prop)
    (scope : MutexSourceScope ProtocolState world (ClientOperation client) ClientOperation.invoke)
    (native : SourcePrefixBoundary ProtocolState world (ClientOperation client) io memory exceptions partialMemory.atomic
      ClientOperation.invoke interference scope)
    (before after : world × ProtocolState)
    (sourceScope : client.ProtocolCell (fun mutex => scope.covers mutex initialized before.1))
    (contents : client.ProtocolCell (fun mutex => memory.contents mutex before.1 before.2))
    (request : Request) (returned : CheckedRequest client request) (completed : CompletedResponse request returned.val)
    (executed : client.ExecutesRequestBody request memory.atomic before returned after)
    (sent received : Fd → world → List UInt8) (writes : Channel.WriteJournalBoundary io sent)
    (reads : Channel.ReadJournalBoundary io received)
    (writeFrames : Channel.WriteFrameBoundary io (received client.descriptor))
    (readFrames : Channel.ReadFrameBoundary io (sent client.descriptor))
    (position : world → Nat) (sentAt receivedAt : Nat → List UInt8)
    (sentObserved : ∀ state, sent client.descriptor state = sentAt (position state))
    (receivedObserved : ∀ state, received client.descriptor state = receivedAt (position state))
    (ioOrdered : ∀ {α} (action : IO α) before after result,
      io.execute action before result after → position before ≤ position after)
    (ambient : ∀ before after, interference before after → position before ≤ position after ∧
      sent client.descriptor after = sent client.descriptor before ∧ received client.descriptor after = received client.descriptor before) :
    ∃ (prior : List Packet) (current : Packet), current.request = request ∧
      SessionClientCuts.Packets sentAt receivedAt (position initialized) prior (position before.1) ∧
      SessionClientCuts.Packets sentAt receivedAt (position initialized) (prior ++ [current]) (position after.1) := by
  obtain ⟨epoch⟩ := completed_body_epoch io memory client request before after returned completed executed
  have ready := (epoch.counts io client.descriptor request before after).1
  obtain ⟨count, _, history, _, _⟩ := initialized_ready_has_epochs io partialIO runtime partialRuntime memory allocation partialMemory exceptions failures
    client descriptor allocated initialized before.1 created interference scope native sourceScope before.2 contents ready
  obtain ⟨prior, _, source⟩ := SessionClientCuts.source_packets io runtime sent received writes reads client.descriptor writeFrames readFrames
    position sentAt receivedAt sentObserved receivedObserved ioOrdered interference ambient (initialized, ProtocolState.initial) before count history
  obtain ⟨current, same, output, input⟩ := epoch.journals io runtime sent received writes reads client.descriptor request writeFrames readFrames before after
  obtain ⟨writtenAt, written, read⟩ := epoch.io_sequence io client.descriptor request before after
  have ordered := Nat.le_trans (ioOrdered _ _ _ _ written) (ioOrdered _ _ _ _ read)
  rw [sentObserved _, sentObserved _] at output
  rw [receivedObserved _, receivedObserved _] at input
  exact ⟨prior, current, same, source,
    source.append sentAt receivedAt _ _ _ prior [current] (.packet current ordered output input .done)⟩

end Process.SessionBodySource
