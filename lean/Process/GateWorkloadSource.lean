module

public import Process.GateSessionContext
public import Process.GateReadinessContext
public import Process.GatePipeRecoverySource

public section

namespace Process.GateWorkloadSource

open Process.Effect Process.Managed Process.Settlement Process.SessionDuplex ProcessGuard ProcessGuard.Posix

/-- An admitted source invocation has explicit operational startup provenance
and the native/source inputs of the independently checked physical gate proof. -/
structure Admitted (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt) where
  physical : GateSessionContext.Context names io custody holding child owner name writtenAt source
  base : MonadSemantics BaseIO ResourceState
  startup : GateReadinessContext.Origin base (io .client) physical.partialIO child owner name source.gate
  sameWrite : startup.writtenAt = writtenAt

def Certified (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt)
    (admitted : Admitted names io custody holding child owner name writtenAt source)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel) : Prop :=
  source.gate.group.value = child.pid ∧ source.gate.registration.processGroup = source.gate.group ∧
    source.borrowedAt = source.deliveryAt ∧ source.deliveryAt.2.phase = .registered ∧
    source.gate.registration.CustodyCell (fun mutex =>
      custody.enter mutex source.gate.atCall source.borrowedAt.1 ∧
      custody.contents mutex source.borrowedAt.1 source.borrowedAt.2 ∧
      holding mutex source.borrowedAt.1 writtenAt ∧ custody.contents mutex writtenAt source.borrowedAt.2) ∧
    GateSessionContext.PhysicalCustody names admitted.physical.transport.names child source.gate.registration.token writtenAt retirements ∧
    GateReadinessContext.Authenticated (io .client) child owner name source.gate admitted.startup.view
      admitted.startup.directoryLease admitted.startup.before admitted.startup.after

theorem admitted_source_is_certified (names : ResourceNames) (io : Side → MonadSemantics IO ResourceState)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String) (writtenAt : ResourceState)
    (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt)
    (admitted : Admitted names io custody holding child owner name writtenAt source)
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel) :
    Certified names io custody holding child owner name writtenAt source admitted retirements := by
  obtain ⟨pid, group, entered, registered, held, physical⟩ := GateSessionContext.context_has_physical_custody
    names io custody holding child owner name writtenAt source admitted.physical retirements
  have authenticated := GateReadinessContext.origin_authenticates_exact_gate admitted.base (io .client)
    admitted.physical.partialIO child owner name source.gate admitted.startup
  exact ⟨pid, group, entered, registered, held, physical, authenticated⟩

/-- Actual child execution consumes a byte with an earlier original protected
parent write, even when the observed stdin writer uses a published handle.
Authentication and physical custody are derived from that write's admitted
source context; no gate or workload correctness field is assumed. -/
theorem workload_invocation_has_certified_gate (names : ResourceNames)
    (io : Side → MonadSemantics IO ResourceState) (childIO : MonadSemantics IO ResourceState)
    (catching : CatchBoundary IO (io .client)) (runtime : Machine.LoopBoundary childIO)
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState (io .client))
    (holding : Std.Mutex Model.GuardedGroup.State → ResourceState → ResourceState → Prop)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (ordered : ResourceState → ResourceState → Prop) (timeline : GatePipeSource.Timeline (io .client) ordered)
    (pipe : GatePipeSource.NativePipe (io .client) childIO child ordered)
    (writers : GatePipeSource.NativeWriters (io .client) childIO custody holding child owner name ordered pipe)
    (position : ResourceState → Nat)
    (events : GatePipeOriginalSource.WriteEvents (io .client) childIO custody child ordered pipe position)
    (initialized : ResourceState) (connected : pipe.connected initialized)
    (lifetime : ∀ before after bytes, childIO.execute (ProcessGuard.Posix.Native.readRaw 0 1) before (.ok bytes) after →
      ordered initialized before)
    (contexts : ∀ writtenAt (source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt),
      Nonempty (Admitted names io custody holding child owner name writtenAt source))
    (retirements : LeaseLifetimeSource.NativeJournal ResourceState ResourceState.kernel)
    (options : ChildHostOptions) (command : Command) (before after : ResourceState)
    (invoked : ChildHostOwnership.WorkloadInvocation childIO options command before after) :
    command = options.command ∧
      ∃ writtenAt, ∃ source : GatePipeSource.BorrowedWrite (io .client) custody holding child owner name writtenAt,
        ∃ admitted : Admitted names io custody holding child owner name writtenAt source,
          Certified names io custody holding child owner name writtenAt source admitted retirements ∧
          ∃ readBefore readAfter bytes,
            childIO.execute (ProcessGuard.Posix.Native.readRaw 0 1) readBefore (.ok bytes) readAfter ∧
            bytes.data[0]? = some (1 : UInt8) ∧ ordered writtenAt readBefore := by
  obtain ⟨sameCommand, writtenAt, source, readBefore, readAfter, bytes, read, accepted, prior⟩ :=
    GatePipeRecoverySource.workload_invocation_has_original_borrow (io .client) childIO catching runtime custody holding
      child owner name ordered timeline pipe writers position events initialized connected lifetime options command before after invoked
  obtain ⟨admitted⟩ := contexts writtenAt source
  exact ⟨sameCommand, writtenAt, source, admitted,
    admitted_source_is_certified names io custody holding child owner name writtenAt source admitted retirements,
    readBefore, readAfter, bytes, read, accepted, prior⟩

end Process.GateWorkloadSource
