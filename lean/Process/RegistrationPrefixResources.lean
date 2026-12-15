module

public import Process.WirePrefixResources
public import Process.Guard.Registration
import all Process.MemoryResources
import all Process.Guard.Registration
import all Process.Effect

public section

namespace Process.RegistrationPrefixResources

open Process.Effect Process.Settlement Process.MemoryResources ProcessGuard ProcessGuard.Posix
open Process.Guard.Registration

structure ClockFrames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) : Prop where
  clock : partialIO.Frames (ResourceAdvance owned) (liftM IO.monoNanosNow : IO Nat)
  sleep : ∀ milliseconds, partialIO.Frames (ResourceAdvance owned) (liftM (IO.sleep milliseconds) : IO Unit)

private theorem wait_step_frames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (clocks : ClockFrames io partialIO owned)
    (client : Guard.Client.Client) (beforeProbe : IO Unit) (mayRelease : IO Bool) (poll : UInt32) (deadline : Nat) :
    (ReleaseEffects.waitStep poll deadline).All (fun operation =>
      partialIO.Frames (ResourceAdvance owned) (ReleaseEffects.invoke client beforeProbe mayRelease operation)) := by
  refine ⟨clocks.clock, ?_⟩
  intro now
  dsimp only
  split
  · trivial
  · refine ⟨clocks.sleep _, fun _ => ⟨clocks.clock, ?_⟩⟩
    intro woke
    dsimp only
    split <;> trivial

theorem await_checked_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (wire : WirePrefixResources.Control io partialIO owned)
    (clocks : ClockFrames io partialIO owned) (client : Guard.Client.Client) (separate : client.descriptor ∉ owned)
    (token : RegistrationToken) (poll : UInt32) (deadline : Nat) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (probeFrame : partialIO.Frames (ResourceAdvance owned) beforeProbe)
    (permissionFrame : partialIO.Frames (ResourceAdvance owned) mayRelease) :
    partialIO.Frames (ResourceAdvance owned) (ReleaseEffects.awaitChecked client token poll deadline beforeProbe mayRelease) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_ ?_
  · apply Machine.interpret_frames io partialIO wire.runtime _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
    intro state
    refine ⟨probeFrame, ?_⟩
    intro value
    cases value
    refine ⟨permissionFrame, ?_⟩
    intro permitted
    cases permitted with
    | false => exact wait_step_frames io partialIO owned clocks client beforeProbe mayRelease poll deadline
    | true =>
      refine ⟨wire.release_checked client separate token, ?_⟩
      intro result
      dsimp only
      split
      · trivial
      · trivial
      · exact wait_step_frames io partialIO owned clocks client beforeProbe mayRelease poll deadline
  · intro result
    split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

private theorem await_released_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (wire : WirePrefixResources.Control io partialIO owned) (clocks : ClockFrames io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (timeout : Timeout) (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (probeFrame : partialIO.Frames (ResourceAdvance owned) beforeProbe)
    (permissionFrame : partialIO.Frames (ResourceAdvance owned) mayRelease) :
    partialIO.Frames (ResourceAdvance owned) (registration.awaitReleased timeout beforeProbe mayRelease) :=
  PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ clocks.clock
    (fun _ => await_checked_prefix_frame io partialIO owned wire clocks registration.authority.client separate _ _ _
      beforeProbe mayRelease probeFrame permissionFrame)

private theorem signal_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (wire : WirePrefixResources.Control io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (signal : ManagedSignal) : partialIO.Frames (ResourceAdvance owned) (registration.signal signal) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
    (wire.signal registration.authority.client separate _ signal) ?_
  intro result
  cases result <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

private theorem terminate_registered_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (wire : WirePrefixResources.Control io partialIO owned) (clocks : ClockFrames io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (probeFrame : partialIO.Frames (ResourceAdvance owned) beforeProbe)
    (permissionFrame : partialIO.Frames (ResourceAdvance owned) mayRelease) :
    partialIO.Frames (ResourceAdvance owned) (registration.terminateRegistered beforeProbe mayRelease) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
    (signal_prefix_frame io partialIO owned wire registration separate .term) ?_
  intro signaled
  cases signaled with
  | error error => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  | ok value =>
    cases value
    refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
      (await_released_prefix_frame io partialIO owned wire clocks registration separate _ _ _ probeFrame permissionFrame) ?_
    intro awaited
    cases awaited with
    | error error => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
    | ok receipt =>
      cases receipt with
      | some receipt => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
      | none =>
        refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
          (signal_prefix_frame io partialIO owned wire registration separate .kill) ?_
        intro killed
        cases killed with
        | error error => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
        | ok value =>
          cases value
          refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
            (await_released_prefix_frame io partialIO owned wire clocks registration separate _ _ _ probeFrame permissionFrame) ?_
          intro awaited
          split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

private theorem retained_release_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (cache : PrefixControl io partialIO Registration.ReleaseCache owned)
    (authority : Authority) : partialIO.Frames (ResourceAdvance owned) (Registration.retainedRelease authority) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
    (cache.lock_frame _ _ cache.get_frame) ?_
  intro result
  cases result with
  | none => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  | some receipt =>
    rcases receipt with ⟨token, receipt⟩
    dsimp only
    split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

private theorem finish_body_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (custody : PrefixControl io partialIO Model.GuardedGroup.State owned)
    (cache : PrefixControl io partialIO Registration.ReleaseCache owned)
    (exceptions : ExceptionBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.memory.atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.memory.atomic custody.prefixMemory.atomic exceptions)
    (registration : Registration) (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (actionFrame : partialIO.Frames (ResourceAdvance owned) action) :
    custody.prefixMemory.atomic.Frames (WorldAdvance owned) (Registration.finishBody registration action) := by
  refine custody.bind_frame _ _ custody.get_frame ?_
  intro state
  dsimp only
  split
  · exact custody.pure_frame _
  · exact custody.bind_frame _ _ (custody.lift_frame _ (retained_release_prefix_frame io partialIO owned cache _))
      (fun _ => custody.pure_frame _)
  · refine custody.bind_frame _ _ ?_ ?_
    · exact PrefixSemantics.Frames.catching custody.prefixMemory.atomic exceptions catching _
        (fun _ _ _ first rest => first.trans owned _ _ _ rest) _ _
        (custody.lift_frame action actionFrame) (fun _ => custody.pure_frame _)
    · intro result
      cases result with
      | error error => exact custody.bind_frame _ _ (custody.set_frame _) (fun _ => custody.pure_frame _)
      | ok receipt =>
        refine custody.bind_frame _ _ (custody.lift_frame _ (cache.lock_frame _ _ (cache.set_frame _))) ?_
        intro stored
        exact custody.bind_frame _ _ (custody.set_frame _) (fun _ => custody.pure_frame _)

private theorem report_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (authority : Authority) (error : Error)
    (hook : partialIO.Frames (ResourceAdvance owned) (authority.containmentFailure error)) :
    partialIO.Frames (ResourceAdvance owned) (authority.report error) :=
  PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans owned) _ _ hook
    (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)

structure Control (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (owned : List Fd) where
  wire : WirePrefixResources.Control io partialIO owned
  clocks : ClockFrames io partialIO owned
  custody : PrefixControl io partialIO Model.GuardedGroup.State owned
  cache : PrefixControl io partialIO Registration.ReleaseCache owned
  exceptions : ExceptionBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.memory.atomic
  catching : PrefixCatchBoundary (Std.AtomicT Model.GuardedGroup.State IO) custody.memory.atomic custody.prefixMemory.atomic exceptions

set_option backward.do.legacy true in
private theorem finish_released_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (control : Control io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (hooks : registration.ContainmentHook (fun callback => ∀ error, partialIO.Frames (ResourceAdvance owned) (callback error)))
    (action : IO (Except Error (ReleaseEffects.Released registration.token)))
    (actionFrame : partialIO.Frames (ResourceAdvance owned) action) :
    partialIO.Frames (ResourceAdvance owned) (registration.finishReleased action) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
    (control.custody.lock_frame _ _ (finish_body_prefix_frame io partialIO owned control.custody control.cache
      control.exceptions control.catching registration action actionFrame)) ?_
  intro result
  cases result with
  | ok value => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  | error error =>
    have reportFrame : partialIO.Frames (ResourceAdvance owned) (do
        if error.requiresContainment then registration.authority.report error
        pure (.error error : Except Error Unit)) := by
      split
      · exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
          (report_prefix_frame io partialIO owned control.wire.exceptions control.wire.catching _ error (hooks error))
          (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
      · exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
          (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
          (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
    dsimp only
    split
    · refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_ (fun _ => reportFrame)
      exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
        (control.wire.close registration.authority.client separate)
        (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
    · exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
        (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _) (fun _ => reportFrame)

theorem terminate_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (control : Control io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (hooks : registration.ContainmentHook (fun callback => ∀ error, partialIO.Frames (ResourceAdvance owned) (callback error))) :
    partialIO.Frames (ResourceAdvance owned) registration.terminate :=
  finish_released_prefix_frame io partialIO owned control registration separate hooks _
    (terminate_registered_prefix_frame io partialIO owned control.wire control.clocks registration separate _ _
      (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) ())
      (PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) true))

theorem terminate_observing_root_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (control : Control io partialIO owned)
    (registration : Registration) (separate : registration.ClientProperty (fun client => client.descriptor ∉ owned))
    (hooks : registration.ContainmentHook (fun callback => ∀ error, partialIO.Frames (ResourceAdvance owned) (callback error)))
    (beforeProbe : IO Unit) (mayRelease : IO Bool)
    (probeFrame : partialIO.Frames (ResourceAdvance owned) beforeProbe)
    (permissionFrame : partialIO.Frames (ResourceAdvance owned) mayRelease) :
    partialIO.Frames (ResourceAdvance owned) (registration.terminateObservingRootReady beforeProbe mayRelease) :=
  finish_released_prefix_frame io partialIO owned control registration separate hooks _
    (terminate_registered_prefix_frame io partialIO owned control.wire control.clocks registration separate
      beforeProbe mayRelease probeFrame permissionFrame)

end Process.RegistrationPrefixResources
