module

public import Process.ChildRetirement
public import Process.CompletionSource
public import Process.SourceHistory
import all Process.Effect
import all Process.Managed
import all Process.ChildRetirement

public section

namespace Process.ChildPrefixSource

open Process.Effect Process.Managed Process.Settlement Process.ChildRetirement ProcessGuard.Posix

theorem failure_frame_refl (state : State) : FailureFrame state state :=
  ⟨ResourceAdvance.refl [] state.world, rfl, rfl⟩

theorem failure_frame_trans (before middle after : State)
    (first : FailureFrame before middle) (second : FailureFrame middle after) : FailureFrame before after :=
  ⟨first.1.trans [] _ _ _ second.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

def NativeProgress (names : ResourceNames) {α : Type} (before : State)
    (operation : StdinEffects.ReleaseOperation α) (after : State) : Prop :=
  FailureFrame before after ∨ ∃ result, NativeStep names before operation result after

structure NativePrefixBoundary (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop where
  current : ∀ {before after}, partialAtomic.progress get before after → FailureFrame before after
  cached : ∀ {before after}, partialAtomic.progress (released.atomically get) before after → FailureFrame before after
  publish : ∀ {release : StdinEffects.Release} {before after},
    partialAtomic.progress (released.atomically do set (some release)) before after →
      NativeProgress names before (.publish release) after
  retain : ∀ {child : Option StdinEffects.ChildState} {before after},
    partialAtomic.progress (set child) before after → NativeProgress names before (.retain child) after
  lift_inv : ∀ {α : Type} {action : IO α} {before after},
    partialAtomic.progress (liftM action) before after → partialIO.progress action before after
  transfer : ∀ original, partialIO.Frames FailureFrame (StdinEffects.invoke closeWriteHandle (.take original))
  close : ∀ flush stdin, partialIO.Frames FailureFrame
    (StdinEffects.invoke (StdinEffects.closeEndpoint closeHandle flush) (.close stdin))

theorem NativePrefixBoundary.flushCloseFrame
    (native : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle) :
    FlushCloseFrame io closeHandle :=
  fun {stdin} {_} {_} {_} ran => native.close true stdin _ _ (partialIO.returned ran)

theorem take_prefix_frame (io : MonadSemantics IO State) (partialIO : PrefixSemantics IO io)
    (native : ∀ original, partialIO.Frames FailureFrame (StdinEffects.invoke closeWriteHandle (.take original)))
    (child : IO.Process.Child PipedConfig) : partialIO.Frames FailureFrame (StdinEffects.takeChecked child) := by
  refine PrefixSemantics.Frames.bind partialIO FailureFrame failure_frame_trans _ _ ?_ ?_
  · apply Program.interpret_frames io partialIO FailureFrame failure_frame_refl failure_frame_trans
    exact ⟨native child, fun _ => trivial⟩
  · intro checked
    rcases checked with ⟨result, evidence⟩
    cases result <;> exact PrefixSemantics.Frames.pure partialIO FailureFrame failure_frame_refl _

theorem close_prefix_frame (io : MonadSemantics IO State) (partialIO : PrefixSemantics IO io)
    (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : ∀ stdin, partialIO.Frames FailureFrame (StdinEffects.invoke closeHandle (.close stdin)))
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) :
    partialIO.Frames FailureFrame (StdinEffects.closeChecked closeHandle child stdin transferred) := by
  refine PrefixSemantics.Frames.bind partialIO FailureFrame failure_frame_trans _ _ ?_ ?_
  · apply Program.interpret_frames io partialIO FailureFrame failure_frame_refl failure_frame_trans
    exact ⟨native stdin, fun _ => trivial⟩
  · intro checked
    rcases checked with ⟨result, evidence⟩
    cases result with
    | error error => exact PrefixSemantics.Frames.pure partialIO FailureFrame failure_frame_refl _
    | ok value => cases value; exact PrefixSemantics.Frames.pure partialIO FailureFrame failure_frame_refl _

theorem invoke_prefix_refines (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (operation : StdinEffects.ReleaseOperation α) (before after : State)
    (progressed : partialAtomic.progress (StdinEffects.invokeRelease released closeHandle operation) before after) :
    NativeProgress names before operation after := by
  cases operation with
  | current => exact .inl (native.current progressed)
  | cached => exact .inl (native.cached progressed)
  | publish release => exact native.publish progressed
  | retain child => exact native.retain progressed
  | take child => exact .inl (take_prefix_frame io partialIO native.transfer child before after (native.lift_inv progressed))
  | close flush child stdin transferred =>
    exact .inl (close_prefix_frame io partialIO _ (native.close flush) child stdin transferred
      before after (native.lift_inv progressed))

theorem program_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (program : Program StdinEffects.ReleaseOperation α)
    (invoke : ∀ {β}, StdinEffects.ReleaseOperation β → Std.AtomicT (Option StdinEffects.ChildState) IO β)
    (returned : ∀ {β} (operation : StdinEffects.ReleaseOperation β) before after value,
      atomic.execute (invoke operation) before value after → NativeStep names before operation value after)
    (progressed : ∀ {β} (operation : StdinEffects.ReleaseOperation β) before after,
      partialAtomic.progress (invoke operation) before after → NativeProgress names before operation after)
    (completedSafe : ∀ before after trace result, Invariant names pid identity lease before →
      Executes program trace result → Observes (NativeStep names) before trace after →
      Invariant names pid identity lease after)
    (prefixSafe : ∀ {β} (operation : StdinEffects.ReleaseOperation β) before after trace,
      Invariant names pid identity lease before → Invokes program trace operation →
      Observes (NativeStep names) before trace after → Invariant names pid identity lease after)
    (before after : State) (initial : Invariant names pid identity lease before)
    (execution : partialAtomic.progress (program.interpret invoke) before after) :
    Invariant names pid identity lease after := by
  have mapObserved : ∀ {first last trace},
      Observes (fun first operation value last => atomic.execute (invoke operation) first value last) first trace last →
      Observes (NativeStep names) first trace last := by
    intro first last trace observed
    induction observed with
    | nil => exact .nil
    | cons called rest ih => exact .cons (returned _ _ _ _ called) ih
  cases Program.interpret_prefix atomic partialAtomic invoke program before after execution with
  | completed trace value followed observed => exact completedSafe before after trace value initial followed (mapObserved observed)
  | invoking trace operation atCall followed observed active =>
    have observations := mapObserved observed
    have atCallValid := prefixSafe operation before atCall trace initial followed observations
    rcases progressed operation atCall after active with framed | ⟨result, returned⟩
    · exact atCallValid.advance names pid identity lease atCall after framed.1 framed.2.1 framed.2.2
    · have observedCall := observations.append (.cons returned .nil)
      rcases followed.advance result with ⟨value, completed⟩ | ⟨β, next, continued⟩
      · exact completedSafe before after _ value initial completed observedCall
      · exact prefixSafe next before after _ initial continued observedCall

theorem release_source_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (action : String) (before after : State) (initial : Invariant names pid identity lease before)
    (execution : partialAtomic.progress (StdinEffects.releaseCached released closeHandle action) before after) :
    Invariant names pid identity lease after := by
  have programSafe : ∀ first last, Invariant names pid identity lease first →
      partialAtomic.progress ((StdinEffects.releaseProgram action).interpret
        (StdinEffects.invokeRelease released closeHandle)) first last → Invariant names pid identity lease last := by
    intro first last initial progressed
    exact program_prefix_preserves names pid identity lease atomic partialAtomic (StdinEffects.releaseProgram action)
      (StdinEffects.invokeRelease released closeHandle)
      (fun operation first last result executed =>
        invoke_refines names io atomic released closeHandle native operation first last result
          (fun _ => prefixNative.flushCloseFrame) executed)
      (fun operation first last ran => invoke_prefix_refines names io atomic partialIO partialAtomic released closeHandle prefixNative operation first last ran)
      (fun first last trace result valid ran observed => (release_refines names pid identity lease action first last trace result valid ran observed).1)
      (fun operation first last trace valid invoked observed => release_prefix_preserves names pid identity lease action first last trace operation valid invoked observed)
      first last initial progressed
  rcases partialAtomic.bind_inv execution with running | ⟨interpretedAt, checked, ran, returned⟩
  · exact programSafe before after initial running
  · exact partialAtomic.pure_inv returned ▸ programSafe before interpretedAt initial (partialAtomic.returned ran)

theorem close_input_source_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (action : String) (before after : State) (initial : Invariant names pid identity lease before)
    (execution : partialAtomic.progress (StdinEffects.closeInput released closeHandle action) before after) :
    Invariant names pid identity lease after := by
  have programSafe : ∀ first last, Invariant names pid identity lease first →
      partialAtomic.progress ((StdinEffects.closeInputProgram action).interpret
        (StdinEffects.invokeRelease released closeHandle)) first last → Invariant names pid identity lease last := by
    intro first last initial progressed
    exact program_prefix_preserves names pid identity lease atomic partialAtomic (StdinEffects.closeInputProgram action)
      (StdinEffects.invokeRelease released closeHandle)
      (fun operation first last result executed =>
        invoke_refines names io atomic released closeHandle native operation first last result
          (fun _ => prefixNative.flushCloseFrame) executed)
      (fun operation first last ran => invoke_prefix_refines names io atomic partialIO partialAtomic released closeHandle prefixNative operation first last ran)
      (fun first last trace result valid ran observed => (close_input_refines names pid identity lease action first last trace result valid ran observed).1)
      (fun operation first last trace valid invoked observed => close_input_prefix_preserves names pid identity lease action first last trace operation valid invoked observed)
      first last initial progressed
  rcases partialAtomic.bind_inv execution with running | ⟨interpretedAt, checked, ran, returned⟩
  · exact programSafe before after initial running
  · exact partialAtomic.pure_inv returned ▸ programSafe before interpretedAt initial (partialAtomic.returned ran)

inductive Writer : Type → Type where
  | closeInput (action : String) : Writer (Except Error Unit)
  | release (action : String) : Writer (Except Error StdinEffects.Release)

def Writer.invoke (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Writer α → Std.AtomicT (Option StdinEffects.ChildState) IO α
  | .closeInput action => tryCatch (StdinEffects.closeInput released closeHandle action)
      (fun error => pure (.error (.process action (toString error))))
  | .release action => tryCatch (StdinEffects.releaseCached released closeHandle action)
      (fun error => pure (.error (.process action (toString error))))

theorem writer_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (operation : Writer α) (before after : State) (initial : Invariant names pid identity lease before)
    (execution : partialAtomic.progress (operation.invoke released closeHandle) before after) :
    Invariant names pid identity lease after := by
  cases operation with
  | closeInput action =>
    rcases catching.catch_inv execution with running | ⟨failedAt, error, failed, handled⟩
    · exact close_input_source_prefix_preserves names pid identity lease io atomic partialIO partialAtomic released closeHandle
        native prefixNative action before after initial running
    · exact partialAtomic.pure_inv handled ▸ close_input_source_prefix_preserves names pid identity lease io atomic
        partialIO partialAtomic released closeHandle native prefixNative action before failedAt initial (catching.failed failed)
  | release action =>
    rcases catching.catch_inv execution with running | ⟨failedAt, error, failed, handled⟩
    · exact release_source_prefix_preserves names pid identity lease io atomic partialIO partialAtomic released closeHandle
        native prefixNative action before after initial running
    · exact partialAtomic.pure_inv handled ▸ release_source_prefix_preserves names pid identity lease io atomic
        partialIO partialAtomic released closeHandle native prefixNative action before failedAt initial (catching.failed failed)

inductive History
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit)) :
    State → State → Prop where
  | initial : History atomic exceptions released closeHandle state state
  | returned {α : Type} {operation : Writer α} {result : α} : History atomic exceptions released closeHandle initial before →
      atomic.execute (operation.invoke released closeHandle) before result after →
      History atomic exceptions released closeHandle initial after
  | failed {α : Type} {operation : Writer α} : History atomic exceptions released closeHandle initial before →
      exceptions.fails (operation.invoke released closeHandle) before error after →
      History atomic exceptions released closeHandle initial after
  | ambient : History atomic exceptions released closeHandle initial before → FailureFrame before after →
      History atomic exceptions released closeHandle initial after

inductive Run
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit)) :
    State → State → Prop where
  | idle : History atomic exceptions released closeHandle initial after →
      Run atomic partialAtomic exceptions released closeHandle initial after
  | active {α : Type} {operation : Writer α} : History atomic exceptions released closeHandle initial acquired →
      partialAtomic.progress (operation.invoke released closeHandle) acquired current →
      Run atomic partialAtomic exceptions released closeHandle initial current

theorem history_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (before after : State) (initial : Invariant names pid identity lease before)
    (history : History atomic exceptions released closeHandle before after) :
    Invariant names pid identity lease after := by
  induction history with
  | initial => exact initial
  | returned history returned ih =>
    exact writer_prefix_preserves names pid identity lease io atomic partialIO partialAtomic exceptions catching
      released closeHandle native prefixNative _ _ _ ih (partialAtomic.returned returned)
  | failed history failed ih =>
    exact writer_prefix_preserves names pid identity lease io atomic partialIO partialAtomic exceptions catching
      released closeHandle native prefixNative _ _ _ ih (catching.failed failed)
  | ambient history frame ih => exact ih.advance names pid identity lease _ _ frame.1 frame.2.1 frame.2.2

theorem run_from_publication (names : ResourceNames)
    (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO io)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names io atomic partialIO partialAtomic released closeHandle)
    (child : IO.Process.Child PipedConfig) (publishedAt : ResourceState) (after : State)
    (history : Run atomic partialAtomic exceptions released closeHandle ⟨publishedAt, some (.piped child), none⟩ after) :
    Invariant names child.pid (names.child child) (names.stdin child) after := by
  have initial : Invariant names child.pid (names.child child) (names.stdin child)
      ⟨publishedAt, some (.piped child), none⟩ :=
    ⟨(by intro receipt impossible; cases impossible), rfl, rfl, rfl⟩
  cases history with
  | idle history =>
    exact history_preserves names child.pid (names.child child) (names.stdin child) io atomic partialIO
      partialAtomic exceptions catching released closeHandle native prefixNative _ _ initial history
  | active history running =>
    have prior := history_preserves names child.pid (names.child child) (names.stdin child) io atomic partialIO
      partialAtomic exceptions catching released closeHandle native prefixNative _ _ initial history
    exact writer_prefix_preserves names child.pid (names.child child) (names.stdin child) io atomic partialIO partialAtomic
      exceptions catching released closeHandle native prefixNative _ _ _ prior running

def Initialized (io : MonadSemantics IO ResourceState)
    (children : Std.Mutex (Option StdinEffects.ChildState)) (released : Std.Mutex (Option StdinEffects.Release))
    (child : IO.Process.Child PipedConfig) (before after : ResourceState) : Prop :=
  (∃ first last, io.execute (liftM (Std.Mutex.new (none : Option StdinEffects.ChildState))) first children last) ∧
  (∃ first last, io.execute (liftM (Std.Mutex.new (none : Option StdinEffects.Release))) first released last) ∧
  io.execute (children.atomically (set (some (StdinEffects.ChildState.piped child)))) before () after

structure SourceScope where
  covers : ResourceState → ResourceState → Prop

structure SourceBoundary (io : MonadSemantics IO ResourceState)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (locking : LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (children : Std.Mutex (Option StdinEffects.ChildState)) (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (child : IO.Process.Child PipedConfig)
    (scope : SourceScope) : Prop where
  acquired : ∀ {before published current}, Initialized io children released child before published →
    scope.covers published current.world → locking.contents children current → SourceAccess atomic released closeHandle current →
    Run atomic partialAtomic exceptions released closeHandle ⟨published, some (.piped child), none⟩ current
  observed : ∀ {before published current active}, Initialized io children released child before published →
    scope.covers published current → memory.contents children current (some active) →
    ∃ cached, Run atomic partialAtomic exceptions released closeHandle
      ⟨published, some (.piped child), none⟩ ⟨current, some active, cached⟩

theorem control_from_source (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO childIO)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (locking : LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (children : Std.Mutex (Option StdinEffects.ChildState)) (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (child : IO.Process.Child PipedConfig)
    (native : Boundary names childIO atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names childIO atomic partialIO partialAtomic released closeHandle)
    (scope : SourceScope)
    (sources : SourceBoundary io atomic partialAtomic exceptions locking memory children released closeHandle child scope)
    (before published : ResourceState) (initialized : Initialized io children released child before published)
    (closedSource : ∀ state, locking.contents children state → SourceAccess atomic released closeHandle state →
      scope.covers published state.world)
    (enter : ∀ before after, locking.enter children before after → ResourceAdvance [] before after)
    (leave : ∀ before after, locking.leave children before after → ResourceAdvance [] before after) :
    ControlInvariant names io childIO atomic locking child.pid (names.child child) (names.stdin child) children released closeHandle := {
  native := native
  flush := prefixNative.flushCloseFrame
  owned := fun state contents access => run_from_publication names childIO atomic partialIO partialAtomic exceptions catching
    released closeHandle native prefixNative child published state
    (sources.acquired initialized (closedSource state contents access) contents access)
  enter := enter
  unlock := leave
}

theorem read_control_from_source (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO childIO)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (locking : LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (children : Std.Mutex (Option StdinEffects.ChildState)) (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (child : IO.Process.Child PipedConfig)
    (native : Boundary names childIO atomic released closeHandle)
    (prefixNative : NativePrefixBoundary names childIO atomic partialIO partialAtomic released closeHandle)
    (scope : SourceScope)
    (sources : SourceBoundary io atomic partialAtomic exceptions locking memory children released closeHandle child scope)
    (before published : ResourceState) (initialized : Initialized io children released child before published)
    (closedSource : ∀ world active, memory.contents children world (some active) → scope.covers published world)
    (leave : ∀ before after, memory.leave children before after → ResourceAdvance [] before after) :
    ReadControlInvariant names io memory child.pid (names.child child) (names.stdin child) children := {
  owned := by
    intro world active contents current same
    cases same
    obtain ⟨cache, history⟩ := sources.observed initialized (closedSource world current contents) contents
    exact (run_from_publication names childIO atomic partialIO partialAtomic exceptions catching released closeHandle
      native prefixNative child published ⟨world, some current, cache⟩ history).2
  unlock := leave
}

structure NativeControl (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO childIO)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (locking : LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (children : Std.Mutex (Option StdinEffects.ChildState)) (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (child : IO.Process.Child PipedConfig) where
  native : Boundary names childIO atomic released closeHandle
  prefixNative : NativePrefixBoundary names childIO atomic partialIO partialAtomic released closeHandle
  scope : SourceScope
  sources : SourceBoundary io atomic partialAtomic exceptions locking memory children released closeHandle child scope
  accessScope : ∀ before published state, Initialized io children released child before published →
    locking.contents children state → SourceAccess atomic released closeHandle state → scope.covers published state.world
  readScope : ∀ before published world active, Initialized io children released child before published →
    memory.contents children world (some active) → scope.covers published world
  enter : ∀ before after, locking.enter children before after → ResourceAdvance [] before after
  leave : ∀ before after, locking.leave children before after → ResourceAdvance [] before after
  readLeave : ∀ before after, memory.leave children before after → ResourceAdvance [] before after

theorem initialized_owner_controls (names : ResourceNames)
    (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (partialIO : PrefixSemantics IO childIO)
    (partialAtomic : PrefixSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (exceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (catching : PrefixCatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic partialAtomic exceptions)
    (locking : LockBoundary io atomic)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (owner : LaunchCleanupOwner) (child : IO.Process.Child PipedConfig)
    (source : owner.ChildReleaseControl (fun children released closeHandle _ =>
      Nonempty (NativeControl names io childIO atomic partialIO partialAtomic exceptions locking memory
        children released closeHandle child)))
    (before published : ResourceState) (initialized : owner.InitializedCells io child before published) :
    owner.ChildCell (ReadControlInvariant names io memory child.pid (names.child child) (names.stdin child)) ∧
      owner.ChildReleaseControl (fun children released closeHandle _ =>
        ControlInvariant names io childIO atomic locking child.pid (names.child child) (names.stdin child)
          children released closeHandle) := by
  obtain ⟨native⟩ := source
  obtain ⟨childAllocated, publishedChild, releaseAllocated, _⟩ := initialized
  have created : Initialized io _ _ child before published := ⟨childAllocated, releaseAllocated, publishedChild⟩
  exact ⟨read_control_from_source names io childIO atomic partialIO partialAtomic exceptions catching locking memory
      _ _ _ child native.native native.prefixNative native.scope native.sources before published created
      (native.readScope before published · · created) native.readLeave,
    control_from_source names io childIO atomic partialIO partialAtomic exceptions catching locking memory
      _ _ _ child native.native native.prefixNative native.scope native.sources before published created
      (native.accessScope before published · created) native.enter native.leave⟩

end Process.ChildPrefixSource
