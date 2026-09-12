module

public import Process.GatePipePublicationSource

public section

namespace Process.GatePipeRecoverySource

open Process.Effect Process.Managed Process.GatePipeSource Process.GatePipeOriginalSource ProcessGuard.Posix

theorem write_has_original_borrow (parent childIO : MonadSemantics IO world)
    (catching : CatchBoundary IO parent)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (timeline : Timeline parent ordered)
    (pipe : NativePipe parent childIO child ordered)
    (writers : NativeWriters parent childIO memory holding child owner name ordered pipe)
    (position : world → Nat) (events : WriteEvents parent childIO memory child ordered pipe position)
    (writtenAt : world) (payload : ByteArray) (written : pipe.writes child.stdin payload writtenAt) :
    ∃ originalAt, ∃ _source : BorrowedWrite parent memory holding child owner name originalAt,
      ordered originalAt writtenAt := by
  have recover : ∀ index, ∀ current, position current = index →
      ∀ bytes, pipe.writes child.stdin bytes current →
      ∃ originalAt, ∃ source : BorrowedWrite parent memory holding child owner name originalAt,
        ordered originalAt current := by
    intro index
    induction index using Nat.strongRecOn with
    | ind index ih =>
      intro current atIndex bytes written
      cases writers.origin bytes current written with
      | gate source earlier => exact ⟨current, source, timeline.refl current⟩
      | input launcher stdout stderr before publishedAt current handle launched earlier =>
        obtain ⟨first, last, write, published⟩ :=
          GatePipePublicationSource.published_handle_has_native_gate_write parent catching memory ordered timeline
            events.leave owner launcher child name stdout stderr before publishedAt handle launched
        obtain ⟨written, strict⟩ := events.write _ first last write
        have lastBefore := events.monotone _ _ published
        have publishedBefore := events.monotone _ _ earlier
        have decreasing : position first < index := by omega
        obtain ⟨originalAt, source, prior⟩ := ih (position first) decreasing first rfl _ written
        exact ⟨originalAt, source, timeline.trans prior
          (timeline.trans (timeline.returned write) (timeline.trans published earlier))⟩
  exact recover (position writtenAt) writtenAt rfl payload written

theorem workload_invocation_has_original_borrow (parent childIO : MonadSemantics IO world)
    (catching : CatchBoundary IO parent) (runtime : Machine.LoopBoundary childIO)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (holding : Std.Mutex Model.GuardedGroup.State → world → world → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : world → world → Prop) (timeline : Timeline parent ordered)
    (pipe : NativePipe parent childIO child ordered)
    (writers : NativeWriters parent childIO memory holding child owner name ordered pipe)
    (position : world → Nat) (events : WriteEvents parent childIO memory child ordered pipe position)
    (initialized : world) (connected : pipe.connected initialized)
    (lifetime : ∀ before after bytes, childIO.execute (Native.readRaw 0 1) before (.ok bytes) after →
      ordered initialized before)
    (options : ProcessGuard.ChildHostOptions) (command : ProcessGuard.Command) (before after : world)
    (invoked : ChildHostOwnership.WorkloadInvocation childIO options command before after) :
    command = options.command ∧
      ∃ writtenAt, ∃ _source : BorrowedWrite parent memory holding child owner name writtenAt,
        ∃ readBefore readAfter bytes,
          childIO.execute (Native.readRaw 0 1) readBefore (.ok bytes) readAfter ∧
          bytes.data[0]? = some (1 : UInt8) ∧ ordered writtenAt readBefore := by
  obtain ⟨commandMatches, readBefore, readAfter, bytes, read, accepted⟩ :=
    ChildHostOwnership.workload_invocation_reads_release childIO runtime options command before after invoked
  obtain ⟨payload, writtenAt, written, earlier⟩ := pipe.read_origin initialized readBefore readAfter bytes
    connected (lifetime _ _ _ read) read accepted
  obtain ⟨originalAt, source, prior⟩ := write_has_original_borrow parent childIO catching memory holding
    child owner name ordered timeline pipe writers position events writtenAt payload written
  exact ⟨commandMatches, originalAt, source, readBefore, readAfter, bytes, read, accepted,
    timeline.trans prior earlier⟩

end Process.GatePipeRecoverySource
