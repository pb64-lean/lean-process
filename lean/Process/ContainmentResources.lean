module

public import Process.StartupResources
public import Process.MemoryResources
public import Process.RegistrationPrefixResources
import all Process.StartupResources
import all Process.Managed
import all Process.Memory
import all Process.Effect
import all ProcessGuard.Posix

public section

namespace Process.ContainmentResources

open Process.Effect Process.Managed Process.Settlement Process.LaunchResources
open Process.StartupResources ProcessGuard.Posix

abbrev MutexPrefixFrames := @MemoryResources.MutexPrefixFrames

structure SignalFrames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) : Prop where
  signal : ∀ target kind, partialIO.Frames (ResourceAdvance owned) (Native.killRaw target kind)

theorem signal_process_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : SignalFrames io partialIO owned) (pid : Pid) (signal : GroupSignal) :
    partialIO.Frames (ResourceAdvance owned) (signalProcess pid signal) := by
  unfold signalProcess
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  · split
    · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
    · exact native.signal _ _

theorem signal_local_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : SignalFrames io partialIO owned)
    (cached : Option RootEffects.Observation) (pid : UInt32) :
    partialIO.Frames (ResourceAdvance owned) (RootEffects.signalLocalChecked cached pid) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_
    (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
  apply Program.interpret_frames io partialIO _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
  cases cached with
  | some observation => trivial
  | none => exact ⟨signal_process_prefix_frame io partialIO owned native pid .kill, fun _ => trivial⟩

theorem locked_root_signal_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixMemory : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io memory partialIO)
    (owned : List Fd) (mutexFrames : MutexPrefixFrames io partialIO memory prefixMemory owned)
    (native : SignalFrames io partialIO owned) (rootExit : Std.Mutex (Option RootEffects.Observation)) (pid : UInt32) :
    partialIO.Frames (ResourceAdvance owned)
      (rootExit.atomically do RootEffects.signalLocalChecked (← get) pid) := by
  intro before after progressed
  rcases prefixMemory.lock_inv progressed with waiting | ⟨first, last, initial, final, entered, contents, body, departed⟩
  · exact mutexFrames.acquiring _ _ _ waiting
  · have bodyFrame : ResourceAdvance owned first last := by
      rcases prefixMemory.atomic.bind_inv body with getting | ⟨readAt, cached, read, rest⟩
      · have same := congrArg Prod.fst (prefixMemory.get_inv getting)
        dsimp only at same
        exact same ▸ ResourceAdvance.refl owned first
      · obtain ⟨_, same⟩ := memory.get_inv read
        cases same
        exact signal_local_prefix_frame io partialIO owned native cached pid first last (prefixMemory.lift_inv rest)
    exact (mutexFrames.enter rootExit before first entered).trans owned _ _ _
      (bodyFrame.trans owned _ _ _ (mutexFrames.departing rootExit last after departed))

def BeforeGuard : ContainmentEffects.Target → Prop
  | .local _ _ | .inactive => True
  | .guarded _ _ _ => False

theorem body_before_guard_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (native : SignalFrames io partialIO owned)
    (before after : ResourceState × ContainmentEffects.Target) (initial : BeforeGuard before.2)
    (execution : prefixMemory.atomic.progress ContainmentEffects.body before after) :
    ResourceAdvance owned before.1 after.1 := by
  rcases prefixMemory.atomic.bind_inv execution with getting | ⟨readAt, cached, read, continued⟩
  · have same := congrArg Prod.fst (prefixMemory.get_inv getting)
    exact same ▸ ResourceAdvance.refl owned before.1
  · obtain ⟨sameCached, sameRead⟩ := memory.get_inv read
    cases sameRead
    rcases prefixMemory.atomic.bind_inv continued with storing | ⟨storedAt, stored, written, continued⟩
    · have same := prefixMemory.set_inv storing
      exact same ▸ ResourceAdvance.refl owned before.1
    · have storedSame := memory.set_inv written
      cases storedSame
      cases stored
      rw [← sameCached] at initial
      cases cached with
      | guarded registration beforeProbe mayRelease => contradiction
      | inactive =>
        have same := congrArg Prod.fst (prefixMemory.atomic.pure_inv continued)
        exact same ▸ ResourceAdvance.refl owned before.1
      | «local» child rootExit =>
        exact locked_root_signal_prefix_frame io partialIO roots prefixRoots owned rootFrames native rootExit child.pid
          before.1 after.1 (prefixMemory.lift_inv (before := (before.1, ContainmentEffects.Target.inactive)) continued)

theorem contain_before_guard_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (targetFrames : MutexPrefixFrames io partialIO memory prefixMemory owned)
    (native : SignalFrames io partialIO owned) (target : Std.Mutex ContainmentEffects.Target)
    (before after : ResourceState)
    (initial : ∀ entered value, memory.enter target before entered → memory.contents target entered value → BeforeGuard value)
    (execution : partialIO.progress (ContainmentEffects.run target) before after) :
    ResourceAdvance owned before after := by
  rcases prefixMemory.lock_inv execution with waiting | ⟨first, last, initialValue, final, entered, contents, body, departed⟩
  · exact targetFrames.acquiring _ _ _ waiting
  · have bodyFrame := body_before_guard_prefix_frame io partialIO memory prefixMemory roots prefixRoots owned rootFrames native
      (first, initialValue) (last, final) (initial first initialValue entered contents) body
    exact (targetFrames.enter target before first entered).trans owned _ _ _
      (bodyFrame.trans owned _ _ _ (targetFrames.departing target last after departed))

def Compatible (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation)) :
    ContainmentEffects.Target → Prop
  | .inactive => True
  | .local actual roots => actual = child ∧ roots = rootExit
  | .guarded _ _ _ => False

theorem Compatible.before_guard (child : IO.Process.Child PipedConfig)
    (rootExit : Std.Mutex (Option RootEffects.Observation)) (target : ContainmentEffects.Target)
    (compatible : Compatible child rootExit target) : BeforeGuard target := by
  cases target <;> simp_all [Compatible, BeforeGuard]

theorem body_prefix_retains_target (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation))
    (before after : ResourceState × ContainmentEffects.Target) (initial : Compatible child rootExit before.2)
    (execution : prefixMemory.atomic.progress ContainmentEffects.body before after) :
    Compatible child rootExit after.2 := by
  rcases prefixMemory.atomic.bind_inv execution with getting | ⟨readAt, cached, read, continued⟩
  · exact congrArg Prod.snd (prefixMemory.get_inv getting) ▸ initial
  · obtain ⟨sameCached, sameRead⟩ := memory.get_inv read
    cases sameRead
    rcases prefixMemory.atomic.bind_inv continued with storing | ⟨storedAt, stored, written, continued⟩
    · rcases prefixMemory.set_value storing with same | inactive
      · exact same ▸ initial
      · rw [inactive]; trivial
    · have storedSame := memory.set_inv written
      cases storedSame
      cases stored
      have inactive : after.2 = .inactive := by
        cases cached with
        | inactive => exact congrArg Prod.snd (prefixMemory.atomic.pure_inv continued)
        | «local» child rootExit => exact prefixMemory.lift_value continued
        | guarded registration beforeProbe mayRelease =>
          rcases prefixMemory.atomic.bind_inv continued with terminated | ⟨terminatedAt, result, ran, returned⟩
          · exact prefixMemory.lift_value terminated
          · exact (congrArg Prod.snd (prefixMemory.atomic.pure_inv returned)).trans (memory.lift_inv ran).1
      rw [inactive]
      trivial

inductive TargetHistory (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation)) :
    (ResourceState × ContainmentEffects.Target) → (ResourceState × ContainmentEffects.Target) → Prop where
  | initial : TargetHistory io partialIO memory prefixMemory child rootExit state state
  | activate : TargetHistory io partialIO memory prefixMemory child rootExit first before →
      memory.atomic.execute (set (ContainmentEffects.Target.local child rootExit)) before () after →
      TargetHistory io partialIO memory prefixMemory child rootExit first after
  | contain : TargetHistory io partialIO memory prefixMemory child rootExit first before →
      prefixMemory.atomic.progress ContainmentEffects.body before after →
      TargetHistory io partialIO memory prefixMemory child rootExit first after
  | ambient : TargetHistory io partialIO memory prefixMemory child rootExit first (before, state) →
      TargetHistory io partialIO memory prefixMemory child rootExit first (after, state)

theorem TargetHistory.preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation))
    (before after : ResourceState × ContainmentEffects.Target) (initial : Compatible child rootExit before.2)
    (history : TargetHistory io partialIO memory prefixMemory child rootExit before after) :
    Compatible child rootExit after.2 := by
  induction history with
  | initial => exact initial
  | activate history written ih =>
    have same := congrArg Prod.snd (memory.set_inv written)
    rw [same]
    exact ⟨rfl, rfl⟩
  | contain history progressed ih =>
    exact body_prefix_retains_target io partialIO memory prefixMemory child rootExit _ _ ih progressed
  | ambient history ih => exact ih

theorem contain_from_source_history_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (targetFrames : MutexPrefixFrames io partialIO memory prefixMemory owned)
    (native : SignalFrames io partialIO owned) (target : Std.Mutex ContainmentEffects.Target)
    (child : IO.Process.Child PipedConfig) (rootExit : Std.Mutex (Option RootEffects.Observation))
    (before after : ResourceState)
    (source : ∀ entered value, memory.enter target before entered → memory.contents target entered value →
      ∃ initial, TargetHistory io partialIO memory prefixMemory child rootExit (initial, .inactive) (entered, value))
    (execution : partialIO.progress (ContainmentEffects.run target) before after) :
    ResourceAdvance owned before after := by
  apply contain_before_guard_prefix_frame io partialIO memory prefixMemory roots prefixRoots owned rootFrames targetFrames native
    target before after _ execution
  intro entered value acquired contents
  obtain ⟨initial, history⟩ := source entered value acquired contents
  exact (history.preserves io partialIO memory prefixMemory child rootExit (initial, .inactive) (entered, value) trivial).before_guard
    child rootExit value

def BorrowedTarget (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (owned : List Fd) :
    ContainmentEffects.Target → Prop
  | .local _ _ | .inactive => True
  | .guarded registration beforeProbe mayRelease =>
      registration.ClientProperty (fun client => client.descriptor ∉ owned) ∧
      registration.ContainmentHook (fun callback => ∀ error, partialIO.Frames (ResourceAdvance owned) (callback error)) ∧
      partialIO.Frames (ResourceAdvance owned) beforeProbe ∧ partialIO.Frames (ResourceAdvance owned) mayRelease

theorem body_borrowed_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (guards : RegistrationPrefixResources.Control io partialIO owned)
    (native : SignalFrames io partialIO owned)
    (before after : ResourceState × ContainmentEffects.Target) (initial : BorrowedTarget io partialIO owned before.2)
    (execution : prefixMemory.atomic.progress ContainmentEffects.body before after) :
    ResourceAdvance owned before.1 after.1 := by
  rcases prefixMemory.atomic.bind_inv execution with getting | ⟨readAt, cached, read, continued⟩
  · have same := congrArg Prod.fst (prefixMemory.get_inv getting)
    exact same ▸ ResourceAdvance.refl owned before.1
  · obtain ⟨sameCached, sameRead⟩ := memory.get_inv read
    cases sameRead
    rcases prefixMemory.atomic.bind_inv continued with storing | ⟨storedAt, stored, written, continued⟩
    · exact prefixMemory.set_inv storing ▸ ResourceAdvance.refl owned before.1
    · have storedSame := memory.set_inv written
      cases storedSame
      cases stored
      rw [← sameCached] at initial
      cases cached with
      | inactive =>
        exact congrArg Prod.fst (prefixMemory.atomic.pure_inv continued) ▸ ResourceAdvance.refl owned before.1
      | «local» child rootExit =>
        exact locked_root_signal_prefix_frame io partialIO roots prefixRoots owned rootFrames native rootExit child.pid
          before.1 after.1 (prefixMemory.lift_inv (before := (before.1, ContainmentEffects.Target.inactive)) continued)
      | guarded registration beforeProbe mayRelease =>
        have frame := RegistrationPrefixResources.terminate_observing_root_prefix_frame io partialIO owned guards registration
          initial.1 initial.2.1 beforeProbe mayRelease initial.2.2.1 initial.2.2.2
        rcases prefixMemory.atomic.bind_inv continued with terminating | ⟨terminatedAt, result, ran, returned⟩
        · exact frame before.1 after.1 (prefixMemory.lift_inv (before := (before.1, ContainmentEffects.Target.inactive)) terminating)
        · have frame := frame before.1 terminatedAt.1 (partialIO.returned (memory.lift_inv ran).2)
          have same := congrArg Prod.fst (prefixMemory.atomic.pure_inv returned)
          exact same ▸ frame

theorem contain_borrowed_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (targetFrames : MutexPrefixFrames io partialIO memory prefixMemory owned)
    (guards : RegistrationPrefixResources.Control io partialIO owned)
    (native : SignalFrames io partialIO owned) (target : Std.Mutex ContainmentEffects.Target)
    (before after : ResourceState)
    (initial : ∀ entered value, memory.enter target before entered → memory.contents target entered value →
      BorrowedTarget io partialIO owned value)
    (execution : partialIO.progress (ContainmentEffects.run target) before after) :
    ResourceAdvance owned before after := by
  rcases prefixMemory.lock_inv execution with waiting | ⟨first, last, initialValue, final, entered, contents, body, departed⟩
  · exact targetFrames.acquiring _ _ _ waiting
  · have bodyFrame := body_borrowed_prefix_frame io partialIO memory prefixMemory roots prefixRoots owned rootFrames guards native
      (first, initialValue) (last, final) (initial first initialValue entered contents) body
    exact (targetFrames.enter target before first entered).trans owned _ _ _
      (bodyFrame.trans owned _ _ _ (targetFrames.departing target last after departed))

theorem body_prefix_clears_or_preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (before after : ResourceState × ContainmentEffects.Target)
    (execution : prefixMemory.atomic.progress ContainmentEffects.body before after) :
    after.2 = before.2 ∨ after.2 = .inactive := by
  rcases prefixMemory.atomic.bind_inv execution with getting | ⟨readAt, cached, read, continued⟩
  · exact .inl (congrArg Prod.snd (prefixMemory.get_inv getting))
  · obtain ⟨sameCached, sameRead⟩ := memory.get_inv read
    cases sameRead
    rcases prefixMemory.atomic.bind_inv continued with storing | ⟨storedAt, stored, written, continued⟩
    · exact prefixMemory.set_value storing
    · have storedSame := memory.set_inv written
      cases storedSame
      cases stored
      apply Or.inr
      cases cached with
      | inactive => exact congrArg Prod.snd (prefixMemory.atomic.pure_inv continued)
      | «local» child rootExit => exact prefixMemory.lift_value continued
      | guarded registration beforeProbe mayRelease =>
        rcases prefixMemory.atomic.bind_inv continued with terminated | ⟨terminatedAt, result, ran, returned⟩
        · exact prefixMemory.lift_value terminated
        · exact (congrArg Prod.snd (prefixMemory.atomic.pure_inv returned)).trans (memory.lift_inv ran).1

inductive BorrowHistory (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (owned : List Fd) :
    (ResourceState × ContainmentEffects.Target) → (ResourceState × ContainmentEffects.Target) → Prop where
  | initial : BorrowHistory io partialIO memory prefixMemory owned state state
  | publish : BorrowHistory io partialIO memory prefixMemory owned first before →
      memory.atomic.execute (set target) before () after → BorrowedTarget io partialIO owned target →
      BorrowHistory io partialIO memory prefixMemory owned first after
  | contain : BorrowHistory io partialIO memory prefixMemory owned first before →
      prefixMemory.atomic.progress ContainmentEffects.body before after →
      BorrowHistory io partialIO memory prefixMemory owned first after
  | ambient : BorrowHistory io partialIO memory prefixMemory owned first (before, state) →
      BorrowHistory io partialIO memory prefixMemory owned first (after, state)

theorem BorrowHistory.preserves (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (owned : List Fd) (before after : ResourceState × ContainmentEffects.Target)
    (initial : BorrowedTarget io partialIO owned before.2)
    (history : BorrowHistory io partialIO memory prefixMemory owned before after) :
    BorrowedTarget io partialIO owned after.2 := by
  induction history with
  | initial => exact initial
  | publish history written target ih =>
    have same := congrArg Prod.snd (memory.set_inv written)
    exact same ▸ target
  | contain history progressed ih =>
    rcases body_prefix_clears_or_preserves io partialIO memory prefixMemory _ _ progressed with same | inactive
    · exact same ▸ ih
    · rw [inactive]; trivial
  | ambient history ih => exact ih

theorem contain_from_borrow_history_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary ContainmentEffects.Target ResourceState io)
    (prefixMemory : Memory.PrefixBoundary ContainmentEffects.Target ResourceState io memory partialIO)
    (roots : Memory.Boundary (Option RootEffects.Observation) ResourceState io)
    (prefixRoots : Memory.PrefixBoundary (Option RootEffects.Observation) ResourceState io roots partialIO)
    (owned : List Fd) (rootFrames : MutexPrefixFrames io partialIO roots prefixRoots owned)
    (targetFrames : MutexPrefixFrames io partialIO memory prefixMemory owned)
    (guards : RegistrationPrefixResources.Control io partialIO owned)
    (native : SignalFrames io partialIO owned) (target : Std.Mutex ContainmentEffects.Target)
    (before after : ResourceState)
    (source : ∀ entered value, memory.enter target before entered → memory.contents target entered value →
      ∃ initial, BorrowHistory io partialIO memory prefixMemory owned (initial, .inactive) (entered, value))
    (execution : partialIO.progress (ContainmentEffects.run target) before after) :
    ResourceAdvance owned before after := by
  apply contain_borrowed_prefix_frame io partialIO memory prefixMemory roots prefixRoots owned rootFrames targetFrames guards native
    target before after _ execution
  intro entered value acquired contents
  obtain ⟨initial, history⟩ := source entered value acquired contents
  exact history.preserves io partialIO memory prefixMemory owned (initial, .inactive) (entered, value) trivial

structure CallbackControl (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) where
  children : MemoryResources.PrefixControl io partialIO (Option StdinEffects.ChildState) owned
  roots : MemoryResources.PrefixControl io partialIO (Option RootEffects.Observation) owned
  exceptions : ExceptionBoundary IO io
  catching : PrefixCatchBoundary IO io partialIO exceptions
  poll : ∀ {config : IO.Process.StdioConfig} (child : IO.Process.Child config),
    partialIO.Frames (ResourceAdvance owned) child.tryWait

theorem poll_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : CallbackControl io partialIO owned) (child : IO.Process.Child config) :
    partialIO.Frames (ResourceAdvance owned) (RootEffects.pollChecked child) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_ ?_
  · apply Program.interpret_frames io partialIO _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
    refine ⟨?_, fun _ => trivial⟩
    exact PrefixSemantics.Frames.catching partialIO native.exceptions native.catching _ (ResourceAdvance.trans owned) _ _
      (PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ (native.poll child)
        (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _))
      (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
  · intro checked
    split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

theorem poll_cached_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (memory : MemoryResources.PrefixControl io partialIO (Option RootEffects.Observation) owned)
    (sample : IO (Except IO.Error (Option RootEffects.Observation)))
    (sampleFrame : partialIO.Frames (ResourceAdvance owned) sample) :
    memory.prefixMemory.atomic.Frames (MemoryResources.WorldAdvance owned) (RootEffects.pollCached sample) := by
  refine memory.bind_frame _ _ memory.get_frame ?_
  intro cached
  cases cached with
  | some observation => exact memory.pure_frame _
  | none =>
    refine memory.bind_frame _ _ (memory.lift_frame _ sampleFrame) ?_
    intro sampled
    cases sampled with
    | error error => exact memory.pure_frame _
    | ok result =>
      cases result with
      | none => exact memory.pure_frame _
      | some observation => exact memory.bind_frame _ _ (memory.set_frame _) (fun _ => memory.pure_frame _)

theorem retained_callbacks_prefix_frames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : CallbackControl io partialIO owned) (owner : LaunchCleanupOwner) :
    owner.RootCallbacksControl (fun beforeProbe mayRelease =>
      partialIO.Frames (ResourceAdvance owned) beforeProbe ∧ partialIO.Frames (ResourceAdvance owned) mayRelease) := by
  have sampleFrame : partialIO.Frames (ResourceAdvance owned) owner.resources.sampleRootPoll := by
    refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
      (native.children.try_lock_frame _ _ native.children.get_frame) ?_
    intro child
    cases child with
    | none => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
    | some child =>
      cases child with
      | none => exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
      | some child => cases child <;> exact poll_prefix_frame io partialIO owned native _
  constructor
  · exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
      (PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
        (native.roots.try_lock_frame _ _ (poll_cached_prefix_frame io partialIO owned native.roots _ sampleFrame))
        (fun result => by cases result <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _))
      (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
  · exact PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _
      (native.roots.try_lock_frame _ _ native.roots.get_frame)
      (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)

end Process.ContainmentResources
