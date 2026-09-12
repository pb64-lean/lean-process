module

public import Process.SessionTransportSource
public import Process.SessionAdmissionAnchor
public import Process.SessionPhysicalChronology
public import Process.AbortRetirementSource
import all Process.SessionTransportSource
import all Process.SessionInitializedSource
import all Process.SessionEpochStart
import all Process.Guard.Client

public section

namespace Process.SessionRequestSource

open Process.Effect Process.Settlement Process.Ownership Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

abbrev Observation (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (before after : ResourceState × ProtocolState) :=
  SessionInitializedSource.ContextualExchange io transport.view transport.process transport.clientEndpoint transport.serverEndpoint
    transport.linearization native.initial native.started native.entry native.serverScope native.timeline.position client
    transport.clientSent transport.clientReceived transport.serverSent transport.serverReceived before after

theorem source_intervals (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (request : Request) (result : Result) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client request result started finished)
    (observed : Observation io client transport native body.before body.after) :
    KernelAdvance [] started.kernel observed.source.dispatch.dispatchAt.kernel ∧
      KernelAdvance [] observed.source.writer.readyAt.kernel body.after.1.kernel := by
  have began := observed.began
  rw [observed.writeOperation, ← observed.writeCall] at began
  obtain ⟨dispatchRecorded, readyRecorded⟩ := SessionPhysicalChronology.writer_cuts_recorded io client transport
    native.timeline.position life recording observed.source.descriptor observed.source.dispatch.current.registrations
    observed.source.dispatch.command observed.source.dispatch.dispatchAt observed.source.writer observed.token began
  have bodyBefore := (recording.enter body.locking.1).2
  have bodyAfter := (recording.leave body.locking.2.1).1
  obtain ⟨requested, responded⟩ := SessionPhysicalChronology.request_response_intervals native.timeline.position life
    body.before.1 observed.source.dispatch.dispatchAt observed.source.writer.readyAt body.after.1
    bodyBefore dispatchRecorded readyRecorded bodyAfter (Nat.le_of_lt observed.requestBeforeDispatch)
    (Nat.le_of_lt observed.responseBeforeReturn)
  exact ⟨(transport.memoryFrames.enter _ _ _ body.locking.1).kernel.trans [] _ _ _ requested, responded⟩

structure AnchoredBody (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (request : Request) (result : Result) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client request result started finished) where
  source : GateTransportSource.Exchange io client transport request result started finished body daemonPid
  ambient : ∀ first last, source.dispatch.quiet first last → SupervisorSource.Ambient (io .server) first last
  prior : ChannelEpoch.InputHistory (io .server) source.descriptor (SupervisorSource.Ambient (io .server))
    admission.state admission.atState source.initial source.started
  requestBeforeDispatch : KernelAdvance [] started.kernel source.dispatch.dispatchAt.kernel
  responseBeforeReturn : KernelAdvance [] source.writer.readyAt.kernel body.after.1.kernel

theorem body_from_admission_anchor (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (request : Request) (result : Result) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client request result started finished)
    (observed : Observation io client transport native body.before body.after)
    (token : RegistrationToken) (identity lease : Nat)
    (admission : CachedReleaseSource.Admission transport.names token identity lease native.initial.daemonPid)
    (initial : ControlEffects.Receive.State native.initial.daemonPid) (atInitial : ResourceState)
    (count : Nat) (countBound : count ≤ observed.context.client.length)
    (seed : SessionEpochStart.Anchor observed.context initial atInitial count)
    (origin : ChannelEpoch.InputHistory (io .server) observed.context.descriptor observed.context.quiet
      admission.state admission.atState seed.initial seed.started)
    (suffix : ChannelEpoch.InputHistory (io .server) observed.context.descriptor observed.context.quiet
      initial atInitial observed.source.dispatch.state observed.source.dispatch.before) :
    Nonempty (AnchoredBody io client transport token identity lease native.initial.daemonPid admission request result started finished body) := by
  have writerBeforeEnd : observed.context.position observed.nativeSource.alignment.exchange.writer.readyAt ≤ observed.context.last := by
    rw [← observed.atEnd, observed.contextPosition, observed.nativeReadyAt]
    exact Nat.le_of_lt observed.responseBeforeReturn
  obtain ⟨alignment, inherited, dispatchAt, readyAt, _, _⟩ := SessionAdmissionAnchor.reanchor_existing io transport.view transport.process
    transport.clientEndpoint transport.serverEndpoint transport.linearization observed.context transport.clientSent transport.clientReceived
    client body.before body.after observed.clientSentObserved observed.clientReceivedObserved observed.atEnd observed.prior observed.current
    observed.packets observed.priorSource observed.nativeSource.alignment writerBeforeEnd admission.state initial admission.atState atInitial
    count countBound seed origin (by simpa only [observed.nativeState, observed.nativeBefore] using suffix)
  let source : GateTransportSource.Exchange io client transport request result started finished body native.initial.daemonPid := {
    descriptor := alignment.exchange.descriptor, initial := alignment.exchange.initial, started := alignment.exchange.started,
    empty := alignment.exchange.empty, dispatch := alignment.exchange.dispatch,
    inputQuiet := by simpa only [observed.contextReceived] using alignment.exchange.inputQuiet,
    inputBaseline := by simpa only [observed.contextReceived] using alignment.exchange.inputBaseline,
    inputFifo := by simpa only [observed.contextReceived] using alignment.exchange.inputFifo,
    writer := alignment.exchange.writer,
    sent := by simpa only [observed.contextSent] using alignment.exchange.sent,
    writeToken := alignment.exchange.writeToken, writeResult := alignment.exchange.writeResult,
    commitBefore := alignment.exchange.commitBefore, commitAfter := alignment.exchange.commitAfter,
    representable := alignment.exchange.representable, writeQuiet := alignment.exchange.writeQuiet,
    committed := alignment.exchange.committed, outputBaseline := alignment.exchange.outputBaseline,
    outputFifo := alignment.exchange.outputFifo }
  obtain ⟨requested, responded⟩ := source_intervals io client transport native life recording request result started finished body observed
  refine ⟨⟨source, ?_, ?_, ?_, ?_⟩⟩
  · intro first last activity
    change alignment.exchange.dispatch.quiet first last at activity
    rw [alignment.quiet, observed.contextQuiet] at activity
    exact activity
  · change ChannelEpoch.InputHistory (io .server) alignment.exchange.descriptor (SupervisorSource.Ambient (io .server))
      admission.state admission.atState alignment.exchange.initial alignment.exchange.started
    rw [alignment.descriptor]
    simpa only [observed.contextQuiet] using inherited
  · change KernelAdvance [] started.kernel alignment.exchange.dispatch.dispatchAt.kernel
    rw [dispatchAt, observed.nativeDispatchAt]
    exact requested
  · change KernelAdvance [] alignment.exchange.writer.readyAt.kernel body.after.1.kernel
    rw [readyAt, observed.nativeReadyAt]
    exact responded

def releaseBody (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (token : RegistrationToken) (started finished : ResourceState)
    (body : CommittedReleaseSource.ReleaseBody (io .client) transport.memory client token started finished) :
    GateTransportSource.Body (io .client) transport.memory client (.release token) (.release false) started finished :=
  ⟨body.before, body.after, body.returned, body.success, body.locking, body.executed⟩

def release_from_anchored (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : CommittedReleaseSource.ReleaseBody (io .client) transport.memory client token started finished)
    (anchored : AnchoredBody io client transport token identity lease daemonPid admission (.release token) (.release false)
      started finished (releaseBody io client transport token started finished body)) :
    CachedReleaseSource.Exchange io client transport token identity lease daemonPid admission started finished body :=
  ⟨anchored.source, anchored.ambient, anchored.prior, anchored.requestBeforeDispatch, anchored.responseBeforeReturn⟩

def abort_from_anchored (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (token : RegistrationToken) (identity lease : Nat) (daemonPid : Pid)
    (admission : CachedReleaseSource.Admission transport.names token identity lease daemonPid)
    (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.abort token) .acknowledged started finished)
    (anchored : AnchoredBody io client transport token identity lease daemonPid admission (.abort token) .acknowledged
      started finished body) :
    AbortRetirementSource.Exchange io client transport token identity lease daemonPid admission started finished body :=
  ⟨anchored.source, anchored.ambient, anchored.prior, anchored.responseBeforeReturn⟩

end Process.SessionRequestSource
