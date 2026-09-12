module

public import Process.RegistryRetention
import all Process.RegistryRetention

public section

namespace Process.LeaseLifetimeSource

open Process.Ownership Process.RegistryRetention ProcessGuard.Posix

inductive RetirementCause where
  | close
  | processExit

/-- Native descriptor retirement commits include closing during process exit. -/
structure RetirementEvent where
  process : Nat
  descriptor : Fd
  lease : Nat
  cause : RetirementCause

structure NativeJournal (world : Type) (kernel : world → KernelState) where
  events : world → List RetirementEvent
  ordered : world → world → Prop
  extendsJournal : ∀ {before after}, ordered before after → (events before).IsPrefix (events after)
  replaced : ∀ {before after descriptor lease}, ordered before after →
    (kernel before).pidfds descriptor = some lease → (kernel after).pidfds descriptor ≠ some lease →
      ∃ event ∈ (events after).drop (events before).length, event.lease = lease
  retired : ∀ {before after lease}, ordered before after →
    (kernel before).leaseRetired lease = false → (kernel after).leaseRetired lease = true →
      ∃ event ∈ (events after).drop (events before).length, event.lease = lease

def ExcludesRetirement (journal : NativeJournal world kernel) (lease : Nat) (before after : world) : Prop :=
  ∀ event ∈ (journal.events after).drop (journal.events before).length, event.lease ≠ lease

theorem interval_retains_original_lease (kernel : world → KernelState) (journal : NativeJournal world kernel)
    (descriptor : Fd) (lease : Nat) (before after : world) (ordered : journal.ordered before after)
    (excluded : ExcludesRetirement journal lease before after) (live : LiveLease (kernel before) descriptor lease) :
    LiveLease (kernel after) descriptor lease := by
  have bound : (kernel after).pidfds descriptor = some lease := by
    by_cases bound : (kernel after).pidfds descriptor = some lease
    · exact bound
    · obtain ⟨event, member, same⟩ := journal.replaced ordered live.1 bound
      exact False.elim (excluded event member same)
  refine ⟨bound, ?_⟩
  cases retired : (kernel after).leaseRetired lease with
  | false => rfl
  | true =>
    obtain ⟨event, member, same⟩ := journal.retired ordered live.2 retired
    exact False.elim (excluded event member same)

end Process.LeaseLifetimeSource
