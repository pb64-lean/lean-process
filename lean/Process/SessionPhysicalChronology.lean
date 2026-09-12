module

public import Process.SessionChronology
public import Process.Settlement
public import Process.CustodyTransport

public section

namespace Process.SessionPhysicalChronology

open Process.Ownership Process.Settlement Process.Effect Process.SessionDuplex
open ProcessGuard ProcessGuard.Posix

/-- Kernel-object lifetime laws at individual native event boundaries. The
projection does not constrain descriptor reuse or assert protocol outcomes. -/
structure NativeLife (position : ResourceState → Nat) where
  kernel : Nat → KernelState
  recorded : ResourceState → Prop
  observed : ∀ state, recorded state → kernel (position state) = state.kernel
  reaped : ∀ index identity, (kernel index).rootReaped identity = true →
    (kernel (index + 1)).rootReaped identity = true
  absent : ∀ index identity, (kernel index).rootReaped identity = true →
    (kernel index).groupAlive identity = false → (kernel (index + 1)).groupAlive identity = false
  retired : ∀ index lease, (kernel index).leaseRetired lease = true →
    (kernel (index + 1)).leaseRetired lease = true
  unreapedPid : ∀ index pid identity, (kernel index).currentPid pid = some identity →
    (kernel index).rootReaped identity = false → (kernel (index + 1)).rootReaped identity = false →
    (kernel (index + 1)).currentPid pid = some identity

/-- Actual IO endpoints, mutex transitions, and native call entries occur at
recorded cuts. Unreachable values of the semantic world are not enumerated. -/
structure Recording (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (position : ResourceState → Nat)
    (native : NativeLife position) : Prop where
  returned : ∀ {α side} {action : IO α} {before after result},
    (io side).execute action before result after → native.recorded before ∧ native.recorded after
  enter : ∀ {mutex before after}, transport.memory.enter mutex before after →
    native.recorded before ∧ native.recorded after
  leave : ∀ {mutex before after}, transport.memory.leave mutex before after →
    native.recorded before ∧ native.recorded after
  began : ∀ {α} {operation : RawOperation α} {token calledAt},
    transport.linearization.began operation token calledAt → native.recorded calledAt

theorem observations_before_recorded
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (position : ResourceState → Nat)
    (native : NativeLife position) (recording : Recording io client transport position native)
    (side : Side) (invoke : ∀ {α}, Op α → IO α)
    (before after : ResourceState) (trace : List (Event Op))
    (observed : Observes (fun first operation value last => (io side).execute (invoke operation) first value last)
      before trace after) (recorded : native.recorded after) : native.recorded before := by
  cases observed with
  | nil => exact recorded
  | cons first remaining => exact (recording.returned first).1

theorem writer_cuts_recorded
    (io : Side → MonadSemantics IO ResourceState) (client : Guard.Client.Client)
    (transport : CustodyTransport.Transport io client) (position : ResourceState → Nat)
    (native : NativeLife position) (recording : Recording io client transport position native)
    (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request)
    (before : ResourceState) (writer : SessionWriteCommit.Writer (io .server) descriptor inventory request before)
    (token : Nat)
    (began : transport.linearization.began (.write .server descriptor writer.payload
      (USize.ofNat writer.offset) (USize.ofNat writer.count)) token writer.calledAt) :
    native.recorded before ∧ native.recorded writer.readyAt := by
  have ready := observations_before_recorded io client transport position native recording .server WriteEffects.invoke
    writer.readyAt writer.calledAt writer.writeTrace writer.observed (recording.began began)
  exact ⟨observations_before_recorded io client transport position native recording .server CustodyEffects.invoke
    before writer.readyAt writer.custodyTrace writer.executed ready, ready⟩

theorem native_event_advances (position : ResourceState → Nat) (native : NativeLife position)
    (index : Nat) : KernelAdvance [] (native.kernel index) (native.kernel (index + 1)) :=
  ⟨by simp, by simp, native.reaped index, native.absent index, native.retired index, native.unreapedPid index⟩

theorem native_events_advance (position : ResourceState → Nat) (native : NativeLife position)
    (first last : Nat) (ordered : first ≤ last) :
    KernelAdvance [] (native.kernel first) (native.kernel last) := by
  induction ordered with
  | refl => exact KernelAdvance.refl [] _
  | @step last earlier ih => exact ih.trans [] _ _ _ (native_event_advances position native last)

/-- Source-derived chronological bounds transport lifetime facts across the
client and supervisor, including native calls that commit before returning. -/
theorem ordered_worlds_advance (position : ResourceState → Nat) (native : NativeLife position)
    (before after : ResourceState) (beforeRecorded : native.recorded before)
    (afterRecorded : native.recorded after) (ordered : position before ≤ position after) :
    KernelAdvance [] before.kernel after.kernel := by
  have advance := native_events_advance position native (position before) (position after) ordered
  simpa only [native.observed before beforeRecorded, native.observed after afterRecorded] using advance

theorem request_response_intervals (position : ResourceState → Nat) (native : NativeLife position)
    (requested dispatched responded returned : ResourceState)
    (requestedRecorded : native.recorded requested) (dispatchedRecorded : native.recorded dispatched)
    (respondedRecorded : native.recorded responded) (returnedRecorded : native.recorded returned)
    (requestBeforeDispatch : position requested ≤ position dispatched)
    (responseBeforeReturn : position responded ≤ position returned) :
    KernelAdvance [] requested.kernel dispatched.kernel ∧ KernelAdvance [] responded.kernel returned.kernel :=
  ⟨ordered_worlds_advance position native requested dispatched requestedRecorded dispatchedRecorded requestBeforeDispatch,
    ordered_worlds_advance position native responded returned respondedRecorded returnedRecorded responseBeforeReturn⟩

end Process.SessionPhysicalChronology
