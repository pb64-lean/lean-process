module

public import Process.GatePrefixSource
public import Process.ConfirmationSource
import all Process.Guard.Registration

public section

namespace Process.GateRequestSource

open Process.Effect Process.Managed Process.Guard.Registration ProcessGuard.Posix

theorem prepared_confirmed_containment_hook (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State world io)
    (registrar : Registrar) (group : ProcessGuard.ProcessGroupId) (tentative : TentativeRegistration)
    (registration : Registration) (before preparedAt confirmAt confirmedAt : world)
    (prepared : io.execute (registrar.prepare group) before (.ok tentative) preparedAt)
    (confirmed : io.execute tentative.confirm confirmAt (.ok registration) confirmedAt) :
    registration.ContainmentHook (· = registrar.containmentFailure) := by
  have same := RegistrationEpoch.confirm_preserves_authority io custody tentative registration confirmAt confirmedAt confirmed
  change registration.authority = tentative.authority at same
  change registration.authority.containmentFailure = registrar.containmentFailure
  rw [same]
  obtain ⟨custodyAt, custodyCell, allocated, continued⟩ := io.bind_inv prepared
  obtain ⟨releaseAt, releaseCell, allocated, continued⟩ := io.bind_inv continued
  obtain ⟨confirmationAt, confirmationCell, allocated, continued⟩ := io.bind_inv continued
  obtain ⟨registerAt, abortCell, allocated, continued⟩ := io.bind_inv continued
  rcases catching.catch_inv continued with ran | ⟨failedAt, error, handled⟩
  · obtain ⟨registeredAt, result, registered, returned⟩ := io.bind_inv ran
    cases result with
    | error error =>
      dsimp only at returned
      split at returned <;>
        obtain ⟨_, _, _, impossible⟩ := io.bind_inv returned <;>
        cases (io.pure_inv impossible).1
    | ok registered =>
      obtain ⟨same, _⟩ := io.pure_inv returned
      cases same
      rfl
  · obtain ⟨closedAt, result, closed, raised⟩ := io.bind_inv handled
    exact False.elim (throwing.throw_inv raised)

theorem gate_preserves_containment_hook (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State world io)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
    (registration : Registration) (before atCall : world) (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall) :
    registration.ContainmentHook (· = registrar.containmentFailure) := by
  obtain ⟨identity, retainedAt, preparedAt, tentativeAt, identifiedAt, confirmedAt, guardedAt,
    tentative, _, prepared, _, _, confirmed, _, _⟩ := GatePrefixSource.gate_native_registration_calls
      io registrar child owner directory name ready group registration before atCall trace followed observed
  exact prepared_confirmed_containment_hook io catching throwing custody registrar group tentative registration
    retainedAt preparedAt identifiedAt confirmedAt prepared confirmed

theorem gate_has_actual_confirm_request (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (custody : Memory.Boundary Model.GuardedGroup.State world io)
    (prefixCustody : Memory.PrefixBoundary Model.GuardedGroup.State world io custody partialIO)
    (cache : Memory.Boundary ConfirmationSource.Cache world io)
    (origins : ∀ tentative, ConfirmationSource.Control io partialIO custody prefixCustody cache tentative)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (directory : Fd) (name : String)
    (ready : ReadyEffects.Accepted directory name child.pid) (group : ProcessGuard.ProcessGroupId)
    (registration : Registration) (before atCall : world) (trace : List (Event GateEffects.Operation))
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) before trace atCall) :
    ∃ (requestAt acknowledgedAt : world) (receipt : Guard.Client.Client.Acknowledged (.confirm registration.token)),
      registration.ClientProperty (fun client => io.execute
        (client.acknowledgeChecked (.confirm registration.token) "unexpected CONFIRM response")
        requestAt (.ok receipt) acknowledgedAt) := by
  obtain ⟨identity, retainedAt, preparedAt, tentativeAt, identifiedAt, confirmedAt, guardedAt,
    tentative, _, prepared, _, _, confirmed, _, _⟩ := GatePrefixSource.gate_native_registration_calls
      io registrar child owner directory name ready group registration before atCall trace followed observed
  obtain ⟨_, _, custodyAt, releaseAt, confirmationAt, registerAt, registered, _, _, _, allocated, _, _⟩ :=
    RegistrationEpoch.prepare_allocates_before_register io catching throwing registrar group retainedAt preparedAt tentative prepared
  let control := origins tentative
  obtain ⟨sameAuthority, requestAt, acknowledgedAt, receipt, requested⟩ := ConfirmationSource.confirm_has_actual_request
    io partialIO custody prefixCustody cache tentative control.scope control.ordered control.native releaseAt confirmationAt
    allocated (fun current stored contents => control.covered releaseAt confirmationAt current stored allocated contents)
    registration identifiedAt confirmedAt confirmed
  obtain ⟨sameToken, _, _, _, sameClient⟩ := RegistrationEpoch.confirmed_resources tentative registration sameAuthority
  rw [sameToken]
  exact ⟨requestAt, acknowledgedAt, receipt, (sameClient _).mpr requested⟩

end Process.GateRequestSource
