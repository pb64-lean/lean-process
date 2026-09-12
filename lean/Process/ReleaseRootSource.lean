module

public import Process.ReleaseCacheSource
public import Process.RootCacheSource
import all Process.ReleaseCacheSource
import all Process.RootCacheSource
import all Process.Managed

public section

namespace Process.ReleaseRootSource

open Process.Effect Process.Managed Process.Settlement Process.RootCacheSource
open Process.ReleaseCacheSource Process.RegistrationEpoch ProcessGuard

theorem publication_release_checks_initialized_root
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (native : RootBoundary names io)
    (children : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (childIO : MonadSemantics IO Process.ChildRetirement.State)
    (childAtomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) Process.ChildRetirement.State)
    (childPartialIO : PrefixSemantics IO childIO)
    (childPartial : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic)
    (childExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) childAtomic)
    (childCatching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO)
      childAtomic childPartial childExceptions)
    (childLocking : Process.ChildRetirement.LockBoundary io childAtomic)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (partialIO : PrefixSemantics IO io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      memory.atomic prefixMemory.atomic exceptions)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (childSources : owner.ChildReleaseControl (fun childMutex released closeHandle _ =>
      Nonempty (Process.ChildPrefixSource.NativeControl names io childIO childAtomic childPartialIO childPartial
        childExceptions childLocking children childMutex released closeHandle child)))
    (source : owner.RootProducersControl (fun wait poll => owner.RootControl (fun mutex _ =>
      Nonempty (WriterSource io memory partialIO prefixMemory exceptions wait poll child mutex))))
    (frames : owner.RootControl (fun mutex _ => ∀ first last,
      memory.leave mutex first last → ResourceAdvance [] first last))
    (spawnedAt publishedAt : ResourceState)
    (initialized : owner.InitializedCells io child spawnedAt publishedAt)
    (runtime : Machine.LoopBoundary io)
    (custody : Memory.Boundary Process.Model.GuardedGroup.State ResourceState io)
    (prefixCustody : Memory.PrefixBoundary Process.Model.GuardedGroup.State ResourceState io custody partialIO)
    (custodyCatching : CatchBoundary (Std.AtomicT Process.Model.GuardedGroup.State IO) custody.atomic) :
    owner.RootCallbacksControl (fun probe ready =>
      ∀ (registration : Process.Guard.Registration.Registration)
        (call : PublicationCall io partialIO custody prefixCustody registration),
        call.action = .terminate probe ready →
        ∃ (permittedAt releasedAt : ResourceState)
          (checked : Process.Guard.Client.Client.CheckedRelease registration.token),
          io.execute ready permittedAt true releasedAt ∧
          releasedAt.kernel.rootReaped (names.child child) = true ∧
          checked.value = .ok .released ∧
          registration.ClientProperty (fun client => io.execute (client.releaseChecked registration.token)
            releasedAt checked call.invokedAt.1)) := by
  have permission := initialized_permission_from_native_sources names io native children childIO childAtomic
    childPartialIO childPartial childExceptions childCatching childLocking memory partialIO prefixMemory exceptions
    catching owner child childSources source frames spawnedAt publishedAt initialized
  dsimp only [LaunchCleanupOwner.RootCallbacksControl] at permission ⊢
  intro registration call sameAction
  obtain ⟨permittedAt, releasedAt, checked, permitted, released, ran⟩ :=
    call.release_invocation io partialIO runtime custody prefixCustody custodyCatching registration
  rw [sameAction] at permitted
  exact ⟨permittedAt, releasedAt, checked, permitted, permission _ _ permitted, released, ran⟩

end Process.ReleaseRootSource
