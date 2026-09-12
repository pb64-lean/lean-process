module

public import Process.SessionEpochStart
public import Process.SessionChronology
public import Process.SupervisorSource
public import ProcessGuard.Supervisor
import all Process.SessionEpochStart
import all Process.SessionDuplex
import all Process.SupervisorSource

public section

namespace Process.SessionChannelContext

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionClientHistory

/-- Native observations for the captured socket pair and the supervisor's
individual ambient operations. Framing and epoch alignment are derived. -/
structure Basis (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (clientEndpoint serverEndpoint : Nat)
    (initial : SupervisorState) where
  base : MonadSemantics BaseIO world
  lifted : BaseLiftBoundary base (io .server)
  runtime : Machine.LoopBoundary (io .server)
  errors : ExceptionBoundary IO (io .server)
  sent : Fd → world → List UInt8
  received : Fd → world → List UInt8
  writes : Channel.WriteJournalBoundary (io .server) sent
  reads : ControlObservation.ReadJournalBoundary (io .server) received
  outputNative : SessionServerOutput.SilentNative (io .server) (sent initial.controlFd)
  inputNative : ControlObservation.Native (io .server) (received initial.controlFd)
  ambient : SupervisorSource.AmbientNative base (io .server) errors
    (Journals.observe view clientEndpoint serverEndpoint)
  sentObserved : ∀ state, sent initial.controlFd state = view.sent serverEndpoint state
  receivedObserved : ∀ state, received initial.controlFd state = view.received serverEndpoint state

theorem ambient_ordered (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (before after : world) (activity : SupervisorSource.Ambient (io .server) before after) :
    timeline.position before ≤ timeline.position after := by
  induction activity with
  | same => exact Nat.le_refl _
  | trans first last ihFirst ihLast => exact Nat.le_trans ihFirst ihLast
  | _ executed => exact timeline.completed_ordered executed

theorem ambient_journals_unchanged (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (clientEndpoint serverEndpoint : Nat)
    (initial : SupervisorState) (basis : Basis io view clientEndpoint serverEndpoint initial)
    (before after : world) (activity : SupervisorSource.Ambient (io .server) before after) :
    basis.sent initial.controlFd after = basis.sent initial.controlFd before ∧
      basis.received initial.controlFd after = basis.received initial.controlFd before := by
  have unchanged := SupervisorSource.ambient_preserves basis.base (io .server) basis.lifted basis.runtime basis.errors
    (Journals.observe view clientEndpoint serverEndpoint) basis.ambient before after activity
  constructor
  · rw [basis.sentObserved, basis.sentObserved]
    exact congrArg Journals.serverSent unchanged
  · rw [basis.receivedObserved, basis.receivedObserved]
    exact congrArg Journals.serverReceived unchanged

theorem global_fifo (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (fresh : (timeline.journals 0).Fifo) (state : world) :
    (Journals.observe view clientEndpoint serverEndpoint state).Fifo := by
  rw [timeline.agrees]
  exact timeline.fifo io view process clientEndpoint serverEndpoint native auxiliary 0 (timeline.position state)
    (Nat.zero_le _) fresh

def from_source (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat)
    (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (timeline : SessionChronology.Boundary io view process clientEndpoint serverEndpoint native auxiliary)
    (initial : SupervisorState) (basis : Basis io view clientEndpoint serverEndpoint initial)
    (started initialized after : world) (empty : initial.framer = Framer.empty)
    (serverSentEmpty : view.sent serverEndpoint started = [])
    (serverReceivedEmpty : view.received serverEndpoint started = [])
    (clientSentEmpty : view.sent clientEndpoint initialized = [])
    (clientReceivedEmpty : view.received clientEndpoint initialized = [])
    (fresh : (timeline.journals 0).Fifo) (packets : List Packet)
    (source : SessionClientCuts.Packets (fun index => (timeline.journals index).clientSent)
      (fun index => (timeline.journals index).clientReceived) (timeline.position initialized) packets (timeline.position after)) :
    SessionEpochStart.Context (io .server) initial.daemonPid where
  runtime := basis.runtime
  sent := basis.sent
  received := basis.received
  descriptor := initial.controlFd
  writes := basis.writes
  reads := basis.reads
  outputNative := basis.outputNative
  inputNative := basis.inputNative
  quiet := SupervisorSource.Ambient (io .server)
  silent := ambient_journals_unchanged io view clientEndpoint serverEndpoint initial basis
  initial := ⟨⟨initial.heartbeat, initial.registrations⟩, initial.framer⟩
  started
  empty
  sentEmpty := (basis.sentObserved started).trans serverSentEmpty
  receivedEmpty := (basis.receivedObserved started).trans serverReceivedEmpty
  position := timeline.position
  ioOrdered := timeline.completed_ordered
  quietOrdered := fun activity => ambient_ordered io view process clientEndpoint serverEndpoint native auxiliary timeline _ _ activity
  clientSent := fun index => (timeline.journals index).clientSent
  clientReceived := fun index => (timeline.journals index).clientReceived
  sentMonotone := fun first last ordered =>
    (timeline.monotone io view process clientEndpoint serverEndpoint native auxiliary first last ordered .client).1
  receivedMonotone := fun first last ordered =>
    (timeline.monotone io view process clientEndpoint serverEndpoint native auxiliary first last ordered .client).2
  first := timeline.position initialized
  last := timeline.position after
  client := packets
  source
  clientSentEmpty := (congrArg Journals.clientSent (timeline.agrees initialized)).symm.trans clientSentEmpty
  clientReceivedEmpty := (congrArg Journals.clientReceived (timeline.agrees initialized)).symm.trans clientReceivedEmpty
  inputFifo := by
    intro state
    have fifo := global_fifo io view process clientEndpoint serverEndpoint native auxiliary timeline fresh state
    rw [basis.receivedObserved]
    have observed := congrArg Journals.clientSent (timeline.agrees state)
    rw [← observed]
    exact fifo.2
  outputFifo := by
    intro state
    have fifo := global_fifo io view process clientEndpoint serverEndpoint native auxiliary timeline fresh state
    rw [basis.sentObserved]
    have observed := congrArg Journals.clientReceived (timeline.agrees state)
    rw [← observed]
    exact fifo.1

end Process.SessionChannelContext
