module

public import Process.SessionRegistrationSource
public import Process.SessionLookupSource
public import Process.SessionRegistrationSeed
import all Process.SessionTransportSource
import all Process.SessionInitializedSource

public section

namespace Process.SessionRequestsSource

open Process.Effect Process.Settlement Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client

inductive Operation where
  | confirm
  | release
  | abort

def Operation.request (token : RegistrationToken) : Operation → Request
  | .confirm => .confirm token
  | .release => .release token
  | .abort => .abort token

def Operation.result : Operation → Result
  | .confirm | .abort => .acknowledged
  | .release => .release false

theorem Operation.not_ping (operation : Operation) (token : RegistrationToken) :
    operation.request token ≠ .ping := by
  cases operation <;> simp [request]

/-- Private client source coverage at each acquired registration request body. -/
def Covered (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (token : RegistrationToken) : Prop :=
  ∀ (operation : Operation) started finished
    (body : GateTransportSource.Body (io .client) transport.memory client (operation.request token)
      operation.result started finished),
    SessionTransportSource.Covered io client transport native body.before.1

theorem observed_lookup (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (token : RegistrationToken) (operation : Operation) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (operation.request token)
      operation.result started finished)
    (observed : SessionRequestSource.Observation io client transport native body.before body.after) :
    ∃ entry, observed.source.dispatch.current.registrations.findToken? token = some entry := by
  cases operation with
  | confirm =>
    exact SessionLookupSource.confirm_exchange_has_lookup io client transport token started finished body
      native.initial.daemonPid observed.source
  | release =>
    exact SessionLookupSource.release_exchange_has_lookup io client transport token started finished body
      native.initial.daemonPid observed.source
  | abort =>
    exact SessionLookupSource.abort_exchange_has_lookup io client transport token started finished body
      native.initial.daemonPid observed.source

theorem body_has_observed_lookup (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (token : RegistrationToken) (covered : Covered io client transport native token)
    (operation : Operation) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (operation.request token)
      operation.result started finished) :
    ∃ observed : SessionRequestSource.Observation io client transport native body.before body.after,
      ∃ entry, observed.source.dispatch.current.registrations.findToken? token = some entry := by
  obtain ⟨observed⟩ := SessionTransportSource.body_has_exchange io client transport native (operation.request token)
    operation.result started finished body (operation.not_ping token) (covered operation started finished body)
  exact ⟨observed, observed_lookup io client transport native token operation started finished body observed⟩

/-- Successful token operations are anchored in the original REGISTER lease
through the initialized client and supervisor source histories. -/
theorem anchored_body (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (registeredAt registerFinished : ResourceState)
    (registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token)
      registeredAt registerFinished)
    (original : SessionRegistrationSource.Registration io client transport native group token identity
      registeredAt registerFinished registerBody)
    (covered : Covered io client transport native token)
    (operation : Operation) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (operation.request token)
      operation.result started finished) :
    ∃ admission : CachedReleaseSource.Admission transport.names token identity original.lease native.initial.daemonPid,
      Nonempty (SessionRequestSource.AnchoredBody io client transport token identity original.lease native.initial.daemonPid
        admission (operation.request token) operation.result started finished body) := by
  obtain ⟨observed, entry, lookup⟩ := body_has_observed_lookup io client transport native token covered operation started finished body
  obtain ⟨seed⟩ := SessionRegistrationSeed.registered_lookup_has_seed io client transport native group token identity registeredAt
    registerFinished registerBody original body.before body.after observed entry lookup
  exact ⟨seed.admission, SessionRequestSource.body_from_admission_anchor io client transport native life recording
    (operation.request token) operation.result started finished body observed token identity original.lease seed.admission
    seed.initial seed.started seed.count seed.bounded seed.anchor seed.origin seed.suffix⟩

theorem release_requests (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (registeredAt registerFinished : ResourceState)
    (registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token)
      registeredAt registerFinished)
    (original : SessionRegistrationSource.Registration io client transport native group token identity
      registeredAt registerFinished registerBody)
    (covered : Covered io client transport native token)
    (registration : Guard.Registration.Registration)
    (actualClient : registration.ClientProperty (· = client)) (sameToken : registration.token = token) :
    Nonempty (CachedReleaseSource.Requests io registration identity original.lease) := by
  subst token
  refine ⟨{ client, actualClient, transport, daemonPid := native.initial.daemonPid, exchanges := ?_ }⟩
  intro started finished body
  obtain ⟨admission, ⟨anchored⟩⟩ := anchored_body io client transport native life recording group registration.token identity
    registeredAt registerFinished registerBody original covered .release started finished
    (SessionRequestSource.releaseBody io client transport registration.token started finished body)
  exact ⟨admission, ⟨SessionRequestSource.release_from_anchored io client transport registration.token identity original.lease
    native.initial.daemonPid admission started finished body anchored⟩⟩

theorem abort_requests (io : Side → MonadSemantics IO ResourceState) (client : Client)
    (transport : CustodyTransport.Transport io client) (native : SessionTransportSource.Native io client transport)
    (life : SessionPhysicalChronology.NativeLife native.timeline.position)
    (recording : SessionPhysicalChronology.Recording io client transport native.timeline.position life)
    (group : ProcessGroupId) (token : RegistrationToken) (identity : Nat)
    (registeredAt registerFinished : ResourceState)
    (registerBody : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token)
      registeredAt registerFinished)
    (original : SessionRegistrationSource.Registration io client transport native group token identity
      registeredAt registerFinished registerBody)
    (covered : Covered io client transport native token)
    (registration : Guard.Registration.TentativeRegistration)
    (actualClient : registration.ClientProperty (· = client)) (sameToken : registration.token = token) :
    Nonempty (AbortRetirementSource.Requests io registration identity original.lease) := by
  subst token
  refine ⟨{ client, actualClient, transport, daemonPid := native.initial.daemonPid, exchanges := ?_ }⟩
  intro started finished body
  obtain ⟨admission, ⟨anchored⟩⟩ := anchored_body io client transport native life recording group registration.token identity
    registeredAt registerFinished registerBody original covered .abort started finished body
  exact ⟨admission, ⟨SessionRequestSource.abort_from_anchored io client transport registration.token identity original.lease
    native.initial.daemonPid admission started finished body anchored⟩⟩

end Process.SessionRequestsSource
