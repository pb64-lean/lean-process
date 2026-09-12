module

public import Process.RootPrepublicationSource
public import Process.SessionRegistrationSource
import all Process.Managed

public section

namespace Process.GateRegistrationSource

open Process.Effect Process.Managed Process.Settlement Process.RootAdmissionSource Process.RootPrepublicationSource
open ProcessGuard ProcessGuard.Posix Process.SessionDuplex

theorem preparation_uses_child_pid (io : MonadSemantics IO ResourceState)
    (partialIO : PrefixSemantics IO io) (calls : ActiveCalls io partialIO)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig) (before after : ResourceState)
    (source : Preparation io partialIO calls owner child before after) : source.group.value = child.pid := by
  have invoked := source.invoked
  unfold GateEffects.program at invoked
  split at invoked
  · cases invoked
  · rename_i same
    simpa using same

theorem active_prepare_acquires_original_lease (names : ResourceNames)
    (io : Side → MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO (io .client))
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState (io .client))
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState (io .client) roots partialIO)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option RootEffects.Observation) IO) roots.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option RootEffects.Observation) IO)
      roots.atomic prefixRoots.atomic exceptions)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (signal : partialIO.Frames (Neutral (names.child child)) (ProcessGuard.Posix.signalProcess child.pid .kill))
    (journal : RootReapingSource.NativeJournal ResourceState ResourceState.kernel)
    (calls : ActiveCalls (io .client) partialIO)
    (callers : CallerScope names (io .client) partialIO calls child owner)
    (rootSource : RootPrepublicationSource.NativeSince names (io .client) partialIO roots prefixRoots exceptions child journal callers.source)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (native : SessionTransportSource.Native io client transport)
    (group : ProcessGroupId) (token : RegistrationToken) (started finished : ResourceState)
    (body : GateTransportSource.Body (io .client) transport.memory client (.register group) (.registered token) started finished)
    (observed : SessionRequestSource.Observation io client transport native body.before body.after)
    (anchor : ResourceState)
    (preparation : Preparation (io .client) partialIO calls owner child anchor observed.source.dispatch.dispatchAt)
    (groupExact : preparation.group = group)
    (initialized : owner.RootControl (fun mutex _ => roots.contents mutex anchor none))
    (original : RootCacheInvariant child.pid (names.child child) anchor none)
    (guardPid : Pid) (empty : native.initial.registrations = RegistrationInventory.empty guardPid native.initial.daemonPid) :
    ∃ registration : SessionRegistrationSource.Registration io client transport native group token (names.child child) started finished body,
      registration.observed = observed := by
  have childPid := preparation_uses_child_pid (io .client) partialIO calls owner child anchor
    observed.source.dispatch.dispatchAt preparation
  rw [groupExact] at childPid
  have atDispatch := (active_prepare_retains_original_identity names (io .client) partialIO roots prefixRoots exceptions
    catching child owner signal journal calls callers rootSource anchor observed.source.dispatch.dispatchAt preparation initialized original).2
  rw [← childPid] at atDispatch
  exact SessionRegistrationSource.observed_registration_has_lease_at_dispatch io client transport native group token
    (names.child child) started finished body observed guardPid empty atDispatch

end Process.GateRegistrationSource
