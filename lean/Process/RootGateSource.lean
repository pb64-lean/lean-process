module

public import Process.RootStartupSource
public import Process.GateRequestSource
import all Process.RootAdmissionSource
import all Process.Managed
import all Process.Guard.Registration

public section

namespace Process.RootGateSource

open Process.Effect Process.Managed Process.Settlement Process.RootAdmissionSource
open Process.Guard.Registration ProcessGuard.Posix

structure AdministrativeNative (io : MonadSemantics IO ResourceState) (identity : Nat) : Prop where
  allocation : ∀ {cell : Type} {value : cell} {mutex : Std.Mutex cell} {before after},
    io.execute (liftM (Std.Mutex.new value)) before mutex after → Neutral identity before after
  reference : ∀ {cell : Type} {reference : IO.Ref cell} {value : cell} {before after},
    io.execute (reference.set value) before () after → Neutral identity before after

theorem advance_state_is_neutral (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary Model.Managed.State ResourceState io) (identity : Nat)
    (frames : ReapCellFrames io memory identity) (supervisor : Std.Mutex Model.Managed.State)
    (command : Model.Managed.Command) (before after : ResourceState) (result : Except Managed.Error Unit)
    (execution : io.execute (StateEffects.advance supervisor command) before result after) : Neutral identity before after := by
  obtain ⟨first, last, initial, final, entered, left, _, _, ran⟩ := memory.lock_inv execution
  obtain ⟨readAt, current, read, continued⟩ := memory.atomic.bind_inv ran
  obtain ⟨_, unchanged⟩ := memory.get_inv read
  cases unchanged
  have worldSame : last = first := by
    dsimp only at continued
    split at continued
    · obtain ⟨storedAt, stored, written, returned⟩ := memory.atomic.bind_inv continued
      cases stored
      have storedState := memory.set_inv written
      obtain ⟨_, returnedState⟩ := memory.atomic.pure_inv returned
      exact congrArg Prod.fst (returnedState.trans storedState)
    · exact congrArg Prod.fst (memory.atomic.pure_inv continued).2
  subst last
  exact Neutral.trans identity _ _ _ (frames.enter supervisor before first entered) (frames.leave supervisor first after left)

theorem prepare_starts_register_with_original_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (child : IO.Process.Child PipedConfig) (native : AdministrativeNative io (names.child child))
    (registrar : Registrar) (group : ProcessGuard.ProcessGroupId) (tentative : TentativeRegistration)
    (before after : ResourceState)
    (original : RootCacheInvariant child.pid (names.child child) before none)
    (execution : io.execute (registrar.prepare group) before (.ok tentative) after) :
    ∃ (registerAt : ResourceState) (registered : Σ token, Guard.Client.Client.Registered group token),
      tentative.token = registered.1 ∧ RootCacheInvariant child.pid (names.child child) registerAt none ∧
      io.execute (registrar.client.registerChecked group) registerAt (.ok registered) after := by
  obtain ⟨_, _, custodyAt, releaseAt, confirmationAt, registerAt, registered, token, custody, release, confirmation, abort, requested⟩ :=
    RegistrationEpoch.prepare_allocates_before_register io catching throwing registrar group before after tentative execution
  have frame := (native.allocation custody).trans (names.child child) _ _ _
    ((native.allocation release).trans (names.child child) _ _ _
      ((native.allocation confirmation).trans (names.child child) _ _ _ (native.allocation abort)))
  exact ⟨registerAt, registered, token, original.advance child.pid (names.child child) before registerAt none frame.1 (fun _ => frame.2), requested⟩

theorem gate_register_starts_with_original_identity (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (child : IO.Process.Child PipedConfig) (native : AdministrativeNative io (names.child child))
    (memory : Memory.Boundary Model.Managed.State ResourceState io)
    (frames : ReapCellFrames io memory (names.child child))
    (custody : Memory.Boundary Model.GuardedGroup.State ResourceState io)
    (registrar : Registrar) (owner : LaunchCleanupOwner) (supervisor : Std.Mutex Model.Managed.State)
    (directory : Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid)
    (group : ProcessGuard.ProcessGroupId) (registration : Registration)
    (readyAt gateAt calledAt : ResourceState) (trace : List (Event GateEffects.Operation))
    (original : RootCacheInvariant child.pid (names.child child) readyAt none)
    (matched : io.execute (StateEffects.advance supervisor .readyPidMatched) readyAt (.ok ()) gateAt)
    (followed : Invokes (GateEffects.program directory name child.pid ready group) trace (.writeGate registration))
    (observed : Observes (fun first operation result last =>
      GateEffects.Invoked io registrar child owner name operation first result last) gateAt trace calledAt) :
    group.value = child.pid ∧ registration.processGroup = group ∧ registration.ClientProperty (· = registrar.client) ∧
      ∃ (registerAt registeredAt : ResourceState) (registered : Σ token, Guard.Client.Client.Registered group token),
        registration.token = registered.1 ∧ RootCacheInvariant child.pid (names.child child) registerAt none ∧
        io.execute (registrar.client.registerChecked group) registerAt (.ok registered) registeredAt := by
  obtain ⟨samePid, retainedAt, preparedAt, tentativeAt, identifiedAt, confirmedAt, guardedAt,
    tentative, retained, prepared, _, _, confirmed, _, _⟩ := GatePrefixSource.gate_native_registration_calls
      io registrar child owner directory name ready group registration gateAt calledAt trace followed observed
  have first := advance_state_is_neutral io memory (names.child child) frames supervisor .readyPidMatched readyAt gateAt (.ok ()) matched
  have second := native.reference retained
  have frame := first.trans (names.child child) _ _ _ second
  have original := original.advance child.pid (names.child child) readyAt retainedAt none frame.1 (fun _ => frame.2)
  obtain ⟨registerAt, registered, token, original, requested⟩ := prepare_starts_register_with_original_identity names io catching throwing
    child native registrar group tentative retainedAt preparedAt original prepared
  have authority := RegistrationEpoch.confirm_preserves_authority io custody tentative registration identifiedAt confirmedAt confirmed
  obtain ⟨sameToken, sameGroup, _, _, sameClient⟩ := RegistrationEpoch.confirmed_resources tentative registration authority
  obtain ⟨groupEq, clientEq, _⟩ := RegistrationEpoch.prepare_allocates_before_register io catching throwing registrar group retainedAt preparedAt tentative prepared
  exact ⟨samePid, sameGroup.trans groupEq, (sameClient _).mpr clientEq,
    registerAt, preparedAt, registered, sameToken.trans token, original, requested⟩

end Process.RootGateSource
