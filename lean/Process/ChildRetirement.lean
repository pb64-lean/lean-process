module

public import Process.Settlement
import all Process.Settlement
import all Process.Managed
import all ProcessGuard.Posix

public section

namespace Process.ChildRetirement

open ProcessGuard.Posix Process.Effect Process.Managed Process.Settlement

structure State where
  world : ResourceState
  active : Option StdinEffects.ChildState
  cached : Option StdinEffects.Release

def ActiveValid (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (world : ResourceState) : StdinEffects.ChildState → Prop
  | .piped child => child.pid = pid ∧ names.child child = identity ∧ names.stdin child = lease
  | .stdinClosePending child stdin _ =>
      child.pid = pid ∧ names.child child = identity ∧ names.handle stdin = lease
  | .stdinClosed child _ => child.pid = pid ∧ names.child child = identity ∧ world.retired lease = true

def Invariant (names : ResourceNames) (pid : UInt32) (identity lease : Nat) (state : State) : Prop :=
  (∀ release, state.cached = some release → release.1 = pid ∧ state.world.retired lease = true) ∧
    match state.active with
    | some child => ActiveValid names pid identity lease state.world child
    | none => ∃ release, state.cached = some release ∧ release.1 = pid ∧ state.world.retired lease = true

def NativeStep (names : ResourceNames) :
    {α : Type} → State → StdinEffects.ReleaseOperation α → α → State → Prop
  | _, before, .current, result, after =>
      ResourceAdvance [] before.world after.world ∧ after.active = before.active ∧
        after.cached = before.cached ∧ result = before.active
  | _, before, .cached, result, after =>
      ResourceAdvance [] before.world after.world ∧ after.active = before.active ∧
        after.cached = before.cached ∧ result = before.cached
  | _, before, .publish result, _, after =>
      ResourceAdvance [] before.world after.world ∧ after.active = before.active ∧ after.cached = some result
  | _, before, .retain active, _, after =>
      ResourceAdvance [] before.world after.world ∧ after.active = active ∧ after.cached = before.cached
  | _, before, .take original, result, after =>
      StdinNativeStep names before.world (.take original) (result.map Subtype.val) after.world ∧
        after.active = before.active ∧ after.cached = before.cached
  | _, before, .close _ _ stdin _, result, after =>
      StdinNativeStep names before.world (.close stdin) (result.map fun _ => ()) after.world ∧
        after.active = before.active ∧ after.cached = before.cached

theorem ActiveValid.advance (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : StdinEffects.ChildState) (before after : ResourceState)
    (valid : ActiveValid names pid identity lease before child)
    (frame : ResourceAdvance [] before after) : ActiveValid names pid identity lease after child := by
  cases child with
  | piped child => exact valid
  | stdinClosePending child stdin transferred => exact valid
  | stdinClosed child receipt => exact ⟨valid.1, valid.2.1, frame.retired lease valid.2.2⟩

theorem Invariant.advance (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (before after : State) (valid : Invariant names pid identity lease before)
    (frame : ResourceAdvance [] before.world after.world)
    (active : after.active = before.active) (cached : after.cached = before.cached) :
    Invariant names pid identity lease after := by
  constructor
  · intro release same
    rw [cached] at same
    obtain ⟨pid, retired⟩ := valid.1 release same
    exact ⟨pid, frame.retired _ retired⟩
  · rw [active]
    cases selected : before.active with
    | none =>
        obtain ⟨release, same, pid, retired⟩ := (by simpa only [selected] using valid.2)
        exact ⟨release, cached.trans same, pid, frame.retired _ retired⟩
    | some child =>
        exact ActiveValid.advance names pid identity lease child before.world after.world
          (by simpa only [selected] using valid.2) frame

theorem Invariant.publish (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (before after : State) (release : StdinEffects.Release)
    (valid : Invariant names pid identity lease before) (samePid : release.1 = pid)
    (frame : ResourceAdvance [] before.world after.world) (retired : before.world.retired lease = true)
    (active : after.active = before.active) (cached : after.cached = some release) :
    Invariant names pid identity lease after := by
  have closed := frame.retired _ retired
  constructor
  · intro actual same
    rw [cached] at same
    cases Option.some.inj same
    exact ⟨samePid, closed⟩
  · rw [active]
    cases selected : before.active with
    | none => exact ⟨release, cached, samePid, closed⟩
    | some child =>
        exact ActiveValid.advance names pid identity lease child before.world after.world
          (by simpa only [selected] using valid.2) frame

theorem Invariant.retain (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (before after : State) (child : StdinEffects.ChildState)
    (valid : Invariant names pid identity lease before)
    (frame : ResourceAdvance [] before.world after.world)
    (active : after.active = some child) (cached : after.cached = before.cached)
    (owned : ActiveValid names pid identity lease after.world child) : Invariant names pid identity lease after := by
  refine ⟨?_, by simpa only [active] using owned⟩
  intro release same
  obtain ⟨samePid, retired⟩ := valid.1 release (cached.symm.trans same)
  exact ⟨samePid, frame.retired _ retired⟩

theorem finish_input_refines (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (action : String)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation)) (result : Except Error Unit)
    (valid : Invariant names pid identity lease before) (samePid : child.pid = pid)
    (sameChild : names.child child = identity) (sameHandle : names.handle stdin = lease)
    (execution : Executes (StdinEffects.finishInput child stdin transferred action) trace result)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after ∧ (result = .ok () → after.world.retired lease = true) := by
  cases execution with
  | call execution =>
    cases observed with
    | cons closed rest =>
      rename_i tail closedResult closedAt
      obtain ⟨native, active, cached⟩ := closed
      obtain ⟨frame, closed⟩ := native
      have closedValid := valid.advance names pid identity lease before closedAt frame active cached
      cases closedResult with
      | error error =>
        cases execution
        cases rest
        exact ⟨closedValid, by intro impossible; cases impossible⟩
      | ok receipt =>
        have retired : closedAt.world.retired lease = true := sameHandle ▸ closed
        cases execution with
        | call execution =>
          cases execution
          cases rest with
          | cons retained rest =>
            cases rest
            obtain ⟨retainedFrame, active, cached⟩ := retained
            have finalRetired := retainedFrame.retired lease retired
            exact ⟨closedValid.retain names pid identity lease closedAt after (.stdinClosed child receipt)
              retainedFrame active cached ⟨samePid, sameChild, finalRetired⟩, fun _ => finalRetired⟩

theorem close_input_refines (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (action : String) (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    (result : Except Error Unit) (valid : Invariant names pid identity lease before)
    (execution : Executes (StdinEffects.closeInputProgram action) trace result)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after ∧ (result = .ok () → after.world.retired lease = true) := by
  cases execution with
  | call execution =>
    cases observed with
    | cons current rest =>
      rename_i tail currentResult currentAt
      obtain ⟨frame, active, cached, selected⟩ := current
      have currentValid := valid.advance names pid identity lease before currentAt frame active cached
      cases currentResult with
      | none =>
        cases execution
        cases rest
        exact ⟨currentValid, by intro impossible; cases impossible⟩
      | some child =>
        have owned : ActiveValid names pid identity lease currentAt.world child := by
          simpa only [active, ← selected] using currentValid.2
        cases child with
        | stdinClosed child receipt =>
          cases execution
          cases rest
          exact ⟨currentValid, fun _ => owned.2.2⟩
        | stdinClosePending child stdin transferred =>
          exact finish_input_refines names pid identity lease child stdin transferred action currentAt after _ result
            currentValid owned.1 owned.2.1 owned.2.2 execution rest
        | piped child =>
          cases execution with
          | call execution =>
            cases rest with
            | cons taken rest =>
              rename_i tail takenResult takenAt
              obtain ⟨native, active, cached⟩ := taken
              obtain ⟨takeFrame, transferred⟩ := native
              have takenValid := currentValid.advance names pid identity lease currentAt takenAt takeFrame active cached
              cases takenResult with
              | error error =>
                cases execution
                cases rest
                exact ⟨takenValid, by intro impossible; cases impossible⟩
              | ok taken =>
                obtain ⟨sameChild, sameHandle, samePid⟩ := transferred
                cases execution with
                | call execution =>
                  cases rest with
                  | cons retained rest =>
                    rename_i pendingAt
                    obtain ⟨retainFrame, active, cached⟩ := retained
                    have pendingValid := takenValid.retain names pid identity lease takenAt pendingAt
                      (.stdinClosePending taken.val.2 taken.val.1 taken.property) retainFrame active cached
                      ⟨samePid.trans owned.1, sameChild.trans owned.2.1, sameHandle.trans owned.2.2⟩
                    exact finish_input_refines names pid identity lease taken.val.2 taken.val.1 taken.property
                      action pendingAt after _ result pendingValid (samePid.trans owned.1)
                      (sameChild.trans owned.2.1) (sameHandle.trans owned.2.2) execution rest

theorem finish_input_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (action : String)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    {α : Type} (operation : StdinEffects.ReleaseOperation α)
    (valid : Invariant names pid identity lease before)
    (invocation : Invokes (StdinEffects.finishInput child stdin transferred action) trace operation)
    (observed : Observes (NativeStep names) before trace after) : Invariant names pid identity lease after := by
  cases invocation with
  | here => cases observed; exact valid
  | step invocation =>
    rename_i tail closedResult
    cases observed with
    | cons closed rest =>
      obtain ⟨native, active, cached⟩ := closed
      have closedValid := valid.advance names pid identity lease before _ native.1 active cached
      cases closedResult with
      | error error => cases invocation
      | ok receipt =>
        cases invocation with
        | here => cases rest; exact closedValid
        | step invocation => cases invocation

theorem close_input_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (action : String) (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    {α : Type} (operation : StdinEffects.ReleaseOperation α)
    (valid : Invariant names pid identity lease before)
    (invocation : Invokes (StdinEffects.closeInputProgram action) trace operation)
    (observed : Observes (NativeStep names) before trace after) : Invariant names pid identity lease after := by
  cases invocation with
  | here => cases observed; exact valid
  | step invocation =>
    rename_i tail currentResult
    cases observed with
    | cons current rest =>
      rename_i currentAt
      obtain ⟨frame, active, cached, selected⟩ := current
      have currentValid := valid.advance names pid identity lease before currentAt frame active cached
      cases currentResult with
      | none => cases invocation
      | some child =>
        have owned : ActiveValid names pid identity lease currentAt.world child := by
          simpa only [active, ← selected] using currentValid.2
        cases child with
        | stdinClosed child receipt => cases invocation
        | stdinClosePending child stdin transferred =>
          exact finish_input_prefix_preserves names pid identity lease child stdin transferred action currentAt after _ operation currentValid invocation rest
        | piped child =>
          cases invocation with
          | here => cases rest; exact currentValid
          | step invocation =>
            rename_i tail takenResult
            cases rest with
            | cons taken rest =>
              rename_i takenAt
              obtain ⟨native, active, cached⟩ := taken
              obtain ⟨takeFrame, transferred⟩ := native
              have takenValid := currentValid.advance names pid identity lease currentAt takenAt takeFrame active cached
              cases takenResult with
              | error error => cases invocation
              | ok taken =>
                obtain ⟨sameChild, sameHandle, samePid⟩ := transferred
                cases invocation with
                | here => cases rest; exact takenValid
                | step invocation =>
                  cases rest with
                  | cons retained rest =>
                    rename_i pendingAt
                    obtain ⟨retainFrame, active, cached⟩ := retained
                    have pendingValid := takenValid.retain names pid identity lease takenAt pendingAt
                      (.stdinClosePending taken.val.2 taken.val.1 taken.property) retainFrame active cached
                      ⟨samePid.trans owned.1, sameChild.trans owned.2.1, sameHandle.trans owned.2.2⟩
                    exact finish_input_prefix_preserves names pid identity lease taken.val.2 taken.val.1 taken.property
                      action pendingAt after _ operation pendingValid invocation rest

theorem publish_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (receipt : StdinEffects.Receipt child.pid)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    {α : Type} (operation : StdinEffects.ReleaseOperation α)
    (valid : Invariant names pid identity lease before) (samePid : child.pid = pid)
    (retired : before.world.retired lease = true)
    (invocation : Invokes (StdinEffects.publishRelease child receipt) trace operation)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after := by
  cases invocation with
  | here => cases observed; exact valid
  | step invocation =>
      cases observed with
      | cons published rest =>
          obtain ⟨frame, active, cached⟩ := published
          have publishedValid := valid.publish names pid identity lease before _ ⟨child.pid, receipt⟩
            samePid frame retired active cached
          cases invocation with
          | here => cases rest; exact publishedValid
          | step invocation => cases invocation

theorem finish_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (action : String)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    {α : Type} (operation : StdinEffects.ReleaseOperation α)
    (valid : Invariant names pid identity lease before)
    (samePid : child.pid = pid) (sameLease : names.handle stdin = lease)
    (invocation : Invokes (StdinEffects.finishRelease child stdin transferred action) trace operation)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after := by
  cases invocation with
  | here => cases observed; exact valid
  | step invocation =>
      rename_i tail result
      cases observed with
      | cons closed rest =>
          obtain ⟨native, active, cached⟩ := closed
          dsimp only [StdinNativeStep] at native
          obtain ⟨frame, meaning⟩ := native
          cases result with
          | error error => cases invocation
          | ok receipt =>
              have retired : _ = true := meaning
              rw [sameLease] at retired
              exact publish_prefix_preserves names pid identity lease child receipt _ after tail operation
                (valid.advance names pid identity lease before _ frame active cached) samePid retired invocation rest

theorem publish_refines (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (receipt : StdinEffects.Receipt child.pid)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    (result : Except Error StdinEffects.Release) (samePid : child.pid = pid)
    (retired : before.world.retired lease = true)
    (execution : Executes (StdinEffects.publishRelease child receipt) trace result)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after ∧
      ∃ release, result = .ok release ∧ release.1 = pid ∧ after.world.retired lease = true := by
  cases execution with
  | call execution =>
      cases execution with
      | call execution =>
          cases execution
          cases observed with
          | cons published rest =>
              obtain ⟨publishFrame, _, published⟩ := published
              cases rest with
              | cons cleared rest =>
                  cases rest
                  obtain ⟨clearFrame, cleared, cached⟩ := cleared
                  have closed := clearFrame.retired _ (publishFrame.retired _ retired)
                  have exactCache := cached.trans published
                  refine ⟨⟨?_, ?_⟩, ⟨child.pid, receipt⟩, rfl, samePid, closed⟩
                  · intro release same
                    rw [exactCache] at same
                    cases Option.some.inj same
                    exact ⟨samePid, closed⟩
                  · rw [cleared]
                    exact ⟨⟨child.pid, receipt⟩, exactCache, samePid, closed⟩

theorem finish_refines (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (action : String)
    (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    (result : Except Error StdinEffects.Release)
    (valid : Invariant names pid identity lease before)
    (samePid : child.pid = pid) (sameLease : names.handle stdin = lease)
    (execution : Executes (StdinEffects.finishRelease child stdin transferred action) trace result)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after ∧
      ∀ release, result = .ok release → release.1 = pid ∧ after.world.retired lease = true := by
  cases execution with
  | call execution =>
      rename_i tail resultClose
      cases observed with
      | cons closed rest =>
          obtain ⟨native, active, cached⟩ := closed
          dsimp only [StdinNativeStep] at native
          obtain ⟨frame, closeMeaning⟩ := native
          cases resultClose with
          | error error =>
              cases execution
              cases rest
              exact ⟨valid.advance names pid identity lease before after frame active cached,
                by intro release impossible; cases impossible⟩
          | ok receipt =>
              have retired : _ = true := closeMeaning
              rw [sameLease] at retired
              obtain ⟨invariant, actual, result, actualPid, retired⟩ :=
                publish_refines names pid identity lease child receipt _ after tail result samePid retired execution rest
              exact ⟨invariant, by
                intro release same
                rw [result] at same
                cases Except.ok.inj same
                exact ⟨actualPid, retired⟩⟩

/-- The production transfer/close/cache program preserves ownership on every returned outcome. -/
theorem release_refines (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (action : String) (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    (result : Except Error StdinEffects.Release)
    (valid : Invariant names pid identity lease before)
    (execution : Executes (StdinEffects.releaseProgram action) trace result)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after ∧
      ∀ release, result = .ok release → release.1 = pid ∧ after.world.retired lease = true := by
  cases execution with
  | call execution =>
      rename_i tail current
      cases observed with
      | cons read rest =>
          rename_i currentState
          obtain ⟨readFrame, active, cached, selected⟩ := read
          have readValid := valid.advance names pid identity lease before currentState readFrame active cached
          have currentActive : currentState.active = current := active.trans selected.symm
          cases current with
          | none =>
              cases execution with
              | call execution =>
                  rename_i tail cachedResult
                  cases rest with
                  | cons loaded rest =>
                      obtain ⟨loadFrame, loadedActive, loadedCache, loaded⟩ := loaded
                      have loadedValid := readValid.advance names pid identity lease currentState _
                        loadFrame loadedActive loadedCache
                      cases cachedResult with
                      | none =>
                          cases execution
                          cases rest
                          exact ⟨loadedValid, by intro release impossible; cases impossible⟩
                      | some release =>
                          cases execution
                          cases rest
                          have retired := loadedValid.1 release (loadedCache.trans loaded.symm)
                          exact ⟨loadedValid, by intro actual same; cases same; exact retired⟩
          | some child =>
              have childValid : ActiveValid names pid identity lease currentState.world child := by
                simpa only [currentActive] using readValid.2
              cases child with
              | stdinClosed child receipt =>
                  obtain ⟨invariant, actual, result, actualPid, retired⟩ :=
                    publish_refines names pid identity lease child receipt currentState after tail result
                      childValid.1 childValid.2.2 execution rest
                  exact ⟨invariant, by
                    intro release same
                    rw [result] at same
                    cases Except.ok.inj same
                    exact ⟨actualPid, retired⟩⟩
              | stdinClosePending child stdin transferred =>
                  exact finish_refines names pid identity lease child stdin transferred action
                    currentState after tail result readValid childValid.1 childValid.2.2 execution rest
              | piped original =>
                  cases execution with
                  | call execution =>
                      rename_i tail takenResult
                      cases rest with
                      | cons taken rest =>
                          rename_i transferredState
                          obtain ⟨native, transferredActive, transferredCached⟩ := taken
                          dsimp only [StdinNativeStep] at native
                          obtain ⟨takeFrame, takeMeaning⟩ := native
                          have transferredValid := readValid.advance names pid identity lease
                            currentState transferredState takeFrame transferredActive transferredCached
                          cases takenResult with
                          | error error =>
                              cases execution
                              cases rest
                              exact ⟨transferredValid, by intro release impossible; cases impossible⟩
                          | ok taken =>
                              obtain ⟨sameChild, sameHandle, samePid⟩ := takeMeaning
                              cases execution with
                              | call execution =>
                                  cases rest with
                                  | cons retained rest =>
                                      rename_i pendingState
                                      obtain ⟨retainFrame, pendingActive, pendingCache⟩ := retained
                                      have pendingValid : Invariant names pid identity lease pendingState := by
                                        constructor
                                        · intro release same
                                          rw [pendingCache] at same
                                          obtain ⟨releasePid, retired⟩ := transferredValid.1 release same
                                          exact ⟨releasePid, retainFrame.retired _ retired⟩
                                        · rw [pendingActive]
                                          exact ⟨samePid.trans childValid.1, sameChild.trans childValid.2.1,
                                            sameHandle.trans childValid.2.2⟩
                                      exact finish_refines names pid identity lease taken.val.2 taken.val.1 taken.property
                                        action pendingState after _ result pendingValid (samePid.trans childValid.1)
                                        (sameHandle.trans childValid.2.2) execution rest

/-- Every executed prefix retains a valid cleanup owner, including before a call that does not return. -/
theorem release_prefix_preserves (names : ResourceNames) (pid : UInt32) (identity lease : Nat)
    (action : String) (before after : State) (trace : List (Event StdinEffects.ReleaseOperation))
    {α : Type} (operation : StdinEffects.ReleaseOperation α)
    (valid : Invariant names pid identity lease before)
    (invocation : Invokes (StdinEffects.releaseProgram action) trace operation)
    (observed : Observes (NativeStep names) before trace after) :
    Invariant names pid identity lease after := by
  cases invocation with
  | here => cases observed; exact valid
  | step invocation =>
      rename_i tail current
      cases observed with
      | cons read rest =>
          rename_i currentState
          obtain ⟨readFrame, active, cached, selected⟩ := read
          have readValid := valid.advance names pid identity lease before currentState readFrame active cached
          have currentActive : currentState.active = current := active.trans selected.symm
          cases current with
          | none =>
              cases invocation with
              | here => cases rest; exact readValid
              | step invocation => cases invocation
          | some child =>
              have childValid : ActiveValid names pid identity lease currentState.world child := by
                simpa only [currentActive] using readValid.2
              cases child with
              | stdinClosed child receipt =>
                  exact publish_prefix_preserves names pid identity lease child receipt currentState after tail
                    operation readValid childValid.1 childValid.2.2 invocation rest
              | stdinClosePending child stdin transferred =>
                  exact finish_prefix_preserves names pid identity lease child stdin transferred action
                    currentState after tail operation readValid childValid.1 childValid.2.2 invocation rest
              | piped original =>
                  cases invocation with
                  | here => cases rest; exact readValid
                  | step invocation =>
                      rename_i tail takenResult
                      cases rest with
                      | cons taken rest =>
                          rename_i transferredState
                          obtain ⟨native, transferredActive, transferredCached⟩ := taken
                          dsimp only [StdinNativeStep] at native
                          obtain ⟨takeFrame, takeMeaning⟩ := native
                          have transferredValid := readValid.advance names pid identity lease
                            currentState transferredState takeFrame transferredActive transferredCached
                          cases takenResult with
                          | error error => cases invocation
                          | ok taken =>
                              obtain ⟨sameChild, sameHandle, samePid⟩ := takeMeaning
                              cases invocation with
                              | here => cases rest; exact transferredValid
                              | step invocation =>
                                  cases rest with
                                  | cons retained rest =>
                                      rename_i pendingState
                                      obtain ⟨retainFrame, pendingActive, pendingCache⟩ := retained
                                      have pendingValid : Invariant names pid identity lease pendingState := by
                                        constructor
                                        · intro release same
                                          rw [pendingCache] at same
                                          obtain ⟨releasePid, retired⟩ := transferredValid.1 release same
                                          exact ⟨releasePid, retainFrame.retired _ retired⟩
                                        · rw [pendingActive]
                                          exact ⟨samePid.trans childValid.1, sameChild.trans childValid.2.1,
                                            sameHandle.trans childValid.2.2⟩
                                      exact finish_prefix_preserves names pid identity lease taken.val.2 taken.val.1
                                        taken.property action pendingState after _ operation pendingValid
                                        (samePid.trans childValid.1) (sameHandle.trans childValid.2.2) invocation rest

def PrimitiveStep (names : ResourceNames) {α : Type} (before : State)
    (operation : StdinEffects.Operation α) (result : α) (after : State) : Prop :=
  StdinNativeStep names before.world operation result after.world ∧
    after.active = before.active ∧ after.cached = before.cached

/-- Individual retained-handle primitives and the four shared-cell operations. -/
structure Boundary (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop where
  current : ∀ {before after result}, atomic.execute get before result after →
    NativeStep names before .current result after
  cached : ∀ {before after result},
    atomic.execute (released.atomically get) before result after →
      NativeStep names before .cached result after
  publish : ∀ {before after release result},
    atomic.execute (released.atomically do set (some release)) before result after →
      NativeStep names before (.publish release) result after
  retain : ∀ {before after child result}, atomic.execute (set child) before result after →
    NativeStep names before (.retain child) result after
  lift_inv : ∀ {α : Type} {action : IO α} {before after result},
    atomic.execute (liftM action) before result after → io.execute action before result after
  transfer : ∀ {original before after result},
    io.execute (StdinEffects.invoke closeWriteHandle (.take original)) before result after →
      PrimitiveStep names before (.take original) result after
  close : ∀ {stdin before after result},
    io.execute (StdinEffects.invoke closeHandle (.close stdin)) before result after →
      PrimitiveStep names before (.close stdin) result after

def FailureFrame (before after : State) : Prop :=
  ResourceAdvance [] before.world after.world ∧ after.active = before.active ∧ after.cached = before.cached

/-- Explicit half-close may flush first. Only its frame needs a separate assumption. -/
def FlushCloseFrame (io : MonadSemantics IO State) (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop :=
  ∀ {stdin before after result},
    io.execute (flushAndCloseWriteHandle closeHandle stdin) before result after → FailureFrame before after

structure FailureBoundary (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop where
  current : ∀ {before after error}, ¬ atomicExceptions.fails (get : Std.AtomicT (Option StdinEffects.ChildState) IO _) before error after
  cached : ∀ {before after error}, ¬ atomicExceptions.fails (released.atomically get : Std.AtomicT (Option StdinEffects.ChildState) IO _) before error after
  publish : ∀ {release : StdinEffects.Release} {before after error},
    ¬ atomicExceptions.fails (released.atomically do set (some release) : Std.AtomicT (Option StdinEffects.ChildState) IO Unit) before error after
  retain : ∀ {child : Option StdinEffects.ChildState} {before after error},
    ¬ atomicExceptions.fails (set child : Std.AtomicT (Option StdinEffects.ChildState) IO Unit) before error after
  lift_inv : ∀ {α : Type} {action : IO α} {before after error},
    atomicExceptions.fails (liftM action) before error after → exceptions.fails action before error after
  transfer : ∀ {original before after error},
    exceptions.fails (StdinEffects.invoke closeWriteHandle (.take original)) before error after → FailureFrame before after
  flush : FlushCloseFrame io closeHandle
  close : ∀ flush, ∀ {stdin before after error},
    exceptions.fails (StdinEffects.invoke (StdinEffects.closeEndpoint closeHandle flush) (.close stdin)) before error after → FailureFrame before after

theorem take_exception_frame (io : MonadSemantics IO State) (exceptions : ExceptionBoundary IO io)
    (native : ∀ {original before after error},
      exceptions.fails (StdinEffects.invoke closeWriteHandle (.take original)) before error after → FailureFrame before after)
    (original : IO.Process.Child PipedConfig) (before after : State) (error : IO.Error)
    (failed : exceptions.fails (StdinEffects.takeChecked original) before error after) : FailureFrame before after := by
  rcases exceptions.bind_inv failed with failed | ⟨middle, checked, _, failed⟩
  · obtain ⟨α, operation, trace, failedAt, invoked, observed, failed⟩ :=
      Program.interpret_exception io exceptions (fun before operation result after =>
        io.execute (StdinEffects.invoke closeWriteHandle operation) before result after)
        (StdinEffects.invoke closeWriteHandle) (fun ran => ran) (StdinEffects.takeProgram original) before after error failed
    cases invoked with
    | here => cases observed; exact native failed
    | step invoked => cases invoked
  · rcases checked with ⟨result, evidence⟩
    cases result <;> exact False.elim (exceptions.pure_never failed)

theorem close_exception_frame (io : MonadSemantics IO State) (exceptions : ExceptionBoundary IO io)
    (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : ∀ {stdin before after error},
      exceptions.fails (StdinEffects.invoke closeHandle (.close stdin)) before error after → FailureFrame before after)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle) (transferred : StdinEffects.Transferred child stdin)
    (before after : State) (error : IO.Error)
    (failed : exceptions.fails (StdinEffects.closeChecked closeHandle child stdin transferred) before error after) : FailureFrame before after := by
  rcases exceptions.bind_inv failed with failed | ⟨middle, checked, _, failed⟩
  · obtain ⟨α, operation, trace, failedAt, invoked, observed, failed⟩ :=
      Program.interpret_exception io exceptions (fun before operation result after =>
        io.execute (StdinEffects.invoke closeHandle operation) before result after)
        (StdinEffects.invoke closeHandle) (fun ran => ran) (StdinEffects.closeProgram stdin) before after error failed
    cases invoked with
    | here => cases observed; exact native failed
    | step invoked => cases invoked
  · rcases checked with ⟨result, evidence⟩
    cases result with
    | error error => exact False.elim (exceptions.pure_never failed)
    | ok closed => cases closed; exact False.elim (exceptions.pure_never failed)

theorem invoke_release_exception_frame (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    {α : Type} (operation : StdinEffects.ReleaseOperation α) (before after : State) (error : IO.Error)
    (failed : atomicExceptions.fails (StdinEffects.invokeRelease released closeHandle operation) before error after) : FailureFrame before after := by
  cases operation with
  | current => exact False.elim (boundary.current failed)
  | cached => exact False.elim (boundary.cached failed)
  | publish release => exact False.elim (boundary.publish failed)
  | retain child => exact False.elim (boundary.retain failed)
  | take child => exact take_exception_frame io exceptions boundary.transfer child before after error (boundary.lift_inv failed)
  | close flush child stdin transferred =>
      exact close_exception_frame io exceptions _ (boundary.close flush) child stdin transferred
        before after error (boundary.lift_inv failed)

theorem take_io_refines (names : ResourceNames) (io : MonadSemantics IO State)
    (native : ∀ {original before after result},
      io.execute (StdinEffects.invoke closeWriteHandle (.take original)) before result after →
        PrimitiveStep names before (.take original) result after)
    (original : IO.Process.Child PipedConfig) (before after : State)
    (result : Except IO.Error {pair : IO.FS.Handle × IO.Process.Child ClosedStdinConfig //
      StdinEffects.Transferred pair.2 pair.1})
    (execution : io.execute (StdinEffects.takeChecked original) before result after) :
    NativeStep names before (.take original) result after := by
  obtain ⟨middle, checked, taken, returned⟩ := io.bind_inv execution
  rcases checked with ⟨outcome, certificate⟩
  have observed : ∃ trace, Executes (StdinEffects.takeProgram original) trace outcome ∧
      Observes (fun first operation value last =>
        io.execute (StdinEffects.invoke closeWriteHandle operation) first value last) before trace middle :=
    Program.interpret_refines io _ (StdinEffects.invoke closeWriteHandle) (fun ran => ran)
      _ before middle ⟨outcome, certificate⟩ taken
  obtain ⟨trace, followed, observed⟩ := observed
  cases followed with
  | call followed =>
      cases followed
      cases observed with
      | cons called rest =>
          cases rest
          have primitive := native called
          cases outcome with
          | error error =>
              obtain ⟨value, state⟩ := io.pure_inv returned
              cases value
              cases state
              exact primitive
          | ok pair =>
              obtain ⟨value, state⟩ := io.pure_inv returned
              cases value
              cases state
              exact primitive

theorem close_io_refines (names : ResourceNames) (io : MonadSemantics IO State) (flush : Bool)
    (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : ∀ {stdin before after result},
      io.execute (StdinEffects.invoke closeHandle (.close stdin)) before result after →
        PrimitiveStep names before (.close stdin) result after)
    (child : IO.Process.Child ClosedStdinConfig) (stdin : IO.FS.Handle)
    (transferred : StdinEffects.Transferred child stdin) (before after : State)
    (result : SysResult (StdinEffects.Receipt child.pid))
    (execution : io.execute (StdinEffects.closeChecked closeHandle child stdin transferred)
      before result after) : NativeStep names before (.close flush child stdin transferred) result after := by
  obtain ⟨middle, checked, closed, returned⟩ := io.bind_inv execution
  rcases checked with ⟨outcome, certificate⟩
  have observed : ∃ trace, Executes (StdinEffects.closeProgram stdin) trace outcome ∧
      Observes (fun first operation value last =>
        io.execute (StdinEffects.invoke closeHandle operation) first value last) before trace middle :=
    Program.interpret_refines io _ (StdinEffects.invoke closeHandle) (fun ran => ran)
      _ before middle ⟨outcome, certificate⟩ closed
  obtain ⟨trace, followed, observed⟩ := observed
  cases followed with
  | call followed =>
      cases followed
      cases observed with
      | cons called rest =>
          cases rest
          have primitive := native called
          cases outcome with
          | error error =>
              obtain ⟨value, state⟩ := io.pure_inv returned
              cases value
              cases state
              exact primitive
          | ok closedUnit =>
              cases closedUnit
              obtain ⟨value, state⟩ := io.pure_inv returned
              cases value
              cases state
              exact primitive

def Flushes : {α : Type} → StdinEffects.ReleaseOperation α → Prop
  | _, .close flush _ _ _ => flush = true
  | _, _ => False

theorem invoke_refines (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    {α : Type} (operation : StdinEffects.ReleaseOperation α) (before after : State) (result : α)
    (flushCloseFrame : Flushes operation → FlushCloseFrame io closeHandle)
    (execution : atomic.execute (StdinEffects.invokeRelease released closeHandle operation) before result after) :
    NativeStep names before operation result after := by
  cases operation with
  | current => exact boundary.current execution
  | cached => exact boundary.cached execution
  | publish release => exact boundary.publish execution
  | retain child => exact boundary.retain execution
  | take original =>
      exact take_io_refines names io boundary.transfer original before after result
        (boundary.lift_inv execution)
  | close flush child stdin transferred =>
      refine close_io_refines names io flush (StdinEffects.closeEndpoint closeHandle flush) ?_
        child stdin transferred before after result (boundary.lift_inv execution)
      cases flush with
      | false => exact boundary.close
      | true =>
        intro stdin before after result closed
        obtain ⟨frame, active, cached⟩ := flushCloseFrame rfl closed
        refine ⟨⟨frame, ?_⟩, active, cached⟩
        obtain ⟨middle, flushed, _, rest⟩ := io.bind_inv closed
        obtain ⟨last, outcome, raw, returned⟩ := io.bind_inv rest
        obtain ⟨same, unchanged⟩ := io.pure_inv returned
        cases unchanged
        cases same
        have retired := (boundary.close (stdin := stdin) raw).1.2
        cases flushed <;> cases outcome <;> first | trivial | exact retired

/-- Post-exit release only closes the retained endpoint directly, including on retries. -/
private theorem release_observations (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (action : String) (before after : State) (result : Except Error StdinEffects.Release)
    (execution : atomic.execute (StdinEffects.releaseCached released closeHandle action) before result after) :
    ∃ trace, Executes (StdinEffects.releaseProgram action) trace result ∧
      Observes (NativeStep names) before trace after := by
  have noFlush : (StdinEffects.releaseProgram action).All (fun op => ¬ Flushes op) := by
    have finish : ∀ child stdin transferred, (StdinEffects.finishRelease child stdin transferred action).All
        (fun op => ¬ Flushes op) := by
      intro child stdin transferred
      refine ⟨by simp [Flushes], ?_⟩
      intro result
      cases result <;> simp [StdinEffects.publishRelease, Program.All, Flushes]
    refine ⟨by simp [Flushes], ?_⟩
    intro current
    cases current with
    | none => exact ⟨by simp [Flushes], fun _ => trivial⟩
    | some child =>
      cases child with
      | stdinClosed => simp [StdinEffects.publishRelease, Program.All, Flushes]
      | stdinClosePending => exact finish _ _ _
      | piped =>
        refine ⟨by simp [Flushes], ?_⟩
        intro result
        cases result with
        | error => trivial
        | ok => exact ⟨by simp [Flushes], fun _ => finish _ _ _⟩
  obtain ⟨trace, followed, observed⟩ := Program.interpretValue_refines atomic
    (fun first op value last => atomic.execute (StdinEffects.invokeRelease released closeHandle op) first value last)
    (StdinEffects.invokeRelease released closeHandle) (fun ran => ran)
    (StdinEffects.releaseProgram action) before after result execution
  refine ⟨trace, followed, ?_⟩
  clear execution
  generalize StdinEffects.releaseProgram action = program at followed noFlush
  induction followed generalizing before with
  | done => cases observed; exact .nil
  | call _ ih =>
    cases observed with
    | cons called rest =>
      exact .cons (invoke_refines names io atomic released closeHandle boundary _ _ _ _
        (fun flush => False.elim (noFlush.1 flush)) called) (ih _ rest (noFlush.2 _))

/-- The actual cached child-release action preserves ownership and proves exact stdin retirement. -/
theorem release_io_refines (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State)
    (result : Except Error StdinEffects.Release)
    (valid : Invariant names pid identity lease before)
    (execution : atomic.execute (StdinEffects.releaseCached released closeHandle action) before result after) :
    Invariant names pid identity lease after ∧
      ∀ release, result = .ok release → release.1 = pid ∧ after.world.retired lease = true := by
  obtain ⟨trace, followed, observed⟩ := release_observations names io atomic released closeHandle boundary
    action before after result execution
  exact release_refines names pid identity lease action before after trace result valid followed observed

theorem close_input_io_refines (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle) (flush : FlushCloseFrame io closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State)
    (result : Except Error Unit) (valid : Invariant names pid identity lease before)
    (execution : atomic.execute (StdinEffects.closeInput released closeHandle action) before result after) :
    Invariant names pid identity lease after ∧ (result = .ok () → after.world.retired lease = true) := by
  obtain ⟨trace, followed, observed⟩ := Program.interpretValue_refines atomic (NativeStep names)
    (StdinEffects.invokeRelease released closeHandle)
    (fun {_} {_} {_} {_} {_} ran =>
      invoke_refines names io atomic released closeHandle boundary _ _ _ _ (fun _ => flush) ran)
    (StdinEffects.closeInputProgram action) before after result execution
  exact close_input_refines names pid identity lease action before after trace result valid followed observed

theorem close_input_exception_preserves (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State) (error : IO.Error)
    (valid : Invariant names pid identity lease before)
    (failed : atomicExceptions.fails (StdinEffects.closeInput released closeHandle action) before error after) :
    Invariant names pid identity lease after := by
  obtain ⟨α, operation, trace, failedAt, invoked, observed, failed⟩ :=
    Program.interpretValue_exception atomic atomicExceptions (NativeStep names) (StdinEffects.invokeRelease released closeHandle)
      (fun {_} {_} {_} {_} {_} ran =>
        invoke_refines names io atomic released closeHandle boundary _ _ _ _ (fun _ => failureBoundary.flush) ran)
      (StdinEffects.closeInputProgram action) before after error failed
  have prefixValid := close_input_prefix_preserves names pid identity lease action before failedAt trace operation valid invoked observed
  obtain ⟨frame, active, cached⟩ := invoke_release_exception_frame io atomic exceptions atomicExceptions released closeHandle
    failureBoundary operation failedAt after error failed
  exact prefixValid.advance names pid identity lease failedAt after frame active cached

theorem release_exception_preserves (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State) (error : IO.Error)
    (valid : Invariant names pid identity lease before)
    (failed : atomicExceptions.fails (StdinEffects.releaseCached released closeHandle action) before error after) :
    Invariant names pid identity lease after := by
  obtain ⟨α, operation, trace, failedAt, invoked, observed, failed⟩ :=
    Program.interpretValue_exception atomic atomicExceptions (NativeStep names) (StdinEffects.invokeRelease released closeHandle)
      (fun {_} {_} {_} {_} {_} ran =>
        invoke_refines names io atomic released closeHandle boundary _ _ _ _ (fun _ => failureBoundary.flush) ran)
      (StdinEffects.releaseProgram action) before after error failed
  have prefixValid := release_prefix_preserves names pid identity lease action before failedAt trace operation valid invoked observed
  obtain ⟨frame, active, cached⟩ := invoke_release_exception_frame io atomic exceptions atomicExceptions released closeHandle
    failureBoundary operation failedAt after error failed
  exact prefixValid.advance names pid identity lease failedAt after frame active cached

theorem close_input_catch_preserves (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State) (result : Except Error Unit)
    (valid : Invariant names pid identity lease before)
    (execution : atomic.execute (tryCatch (StdinEffects.closeInput released closeHandle action)
      (fun error => pure (.error (.process action (toString error))))) before result after) :
    Invariant names pid identity lease after := by
  rcases atomicExceptions.catch_inv execution with original | ⟨failedAt, error, failed, handled⟩
  · exact (close_input_io_refines names io atomic released closeHandle boundary failureBoundary.flush
      pid identity lease action before after result valid original).1
  · have unchanged := (atomic.pure_inv handled).2
    exact unchanged ▸ close_input_exception_preserves names io atomic exceptions atomicExceptions released closeHandle
      boundary failureBoundary pid identity lease action before failedAt error valid failed

theorem release_catch_preserves (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String) (before after : State) (result : Except Error StdinEffects.Release)
    (valid : Invariant names pid identity lease before)
    (execution : atomic.execute (tryCatch (StdinEffects.releaseCached released closeHandle action)
      (fun error => pure (.error (.process action (toString error))))) before result after) :
    Invariant names pid identity lease after := by
  rcases atomicExceptions.catch_inv execution with original | ⟨failedAt, error, failed, handled⟩
  · exact (release_io_refines names io atomic released closeHandle boundary pid identity lease action before after result valid original).1
  · have unchanged := (atomic.pure_inv handled).2
    exact unchanged ▸ release_exception_preserves names io atomic exceptions atomicExceptions released closeHandle
      boundary failureBoundary pid identity lease action before failedAt error valid failed

inductive History (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : State → State → Prop where
  | initial : History io atomic released closeHandle state state
  | closeInput : History io atomic released closeHandle first before →
      atomic.execute (StdinEffects.closeInput released closeHandle action) before result after →
      History io atomic released closeHandle first after
  | release : History io atomic released closeHandle first before →
      atomic.execute (StdinEffects.releaseCached released closeHandle action) before result after →
      History io atomic released closeHandle first after
  | caughtCloseInput : History io atomic released closeHandle first before →
      atomic.execute (tryCatch (StdinEffects.closeInput released closeHandle action)
        (fun error => pure (.error (.process action (toString error))))) before result after →
      History io atomic released closeHandle first after
  | caughtRelease : History io atomic released closeHandle first before →
      atomic.execute (tryCatch (StdinEffects.releaseCached released closeHandle action)
        (fun error => pure (.error (.process action (toString error))))) before result after →
      History io atomic released closeHandle first after
  | ambient : History io atomic released closeHandle first before →
      ResourceAdvance [] before.world after.world → after.active = before.active → after.cached = before.cached →
      History io atomic released closeHandle first after

theorem History.preserves (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (pid : UInt32) (identity lease : Nat) (before after : State)
    (valid : Invariant names pid identity lease before)
    (history : History io atomic released closeHandle before after) : Invariant names pid identity lease after := by
  induction history with
  | initial => exact valid
  | closeInput previous ran ih =>
    exact (close_input_io_refines names io atomic released closeHandle boundary failureBoundary.flush
      pid identity lease _ _ _ _ ih ran).1
  | release previous ran ih => exact (release_io_refines names io atomic released closeHandle boundary pid identity lease _ _ _ _ ih ran).1
  | caughtCloseInput previous ran ih =>
    exact close_input_catch_preserves names io atomic exceptions atomicExceptions released closeHandle boundary failureBoundary
      pid identity lease _ _ _ _ ih ran
  | caughtRelease previous ran ih =>
    exact release_catch_preserves names io atomic exceptions atomicExceptions released closeHandle boundary failureBoundary
      pid identity lease _ _ _ _ ih ran
  | ambient previous frame active cached ih => exact ih.advance names pid identity lease _ _ frame active cached

theorem History.from_spawn (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (boundary : Boundary names io atomic released closeHandle)
    (exceptions : ExceptionBoundary IO io)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (failureBoundary : FailureBoundary io atomic exceptions atomicExceptions released closeHandle)
    (child : IO.Process.Child PipedConfig)
    (initial : ResourceState) (after : State)
    (history : History io atomic released closeHandle ⟨initial, some (.piped child), none⟩ after) :
    Invariant names child.pid (names.child child) (names.stdin child) after := by
  apply History.preserves names io atomic released closeHandle boundary exceptions atomicExceptions failureBoundary
    child.pid (names.child child) (names.stdin child)
    ⟨initial, some (.piped child), none⟩ after _ history
  exact ⟨(by intro release impossible; cases impossible), rfl, rfl, rfl⟩

theorem release_io_frame (names : ResourceNames) (io : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names io atomic released closeHandle)
    (action : String) (before after : State) (result : Except Error StdinEffects.Release)
    (execution : atomic.execute (StdinEffects.releaseCached released closeHandle action) before result after) :
    ResourceAdvance [] before.world after.world := by
  obtain ⟨trace, followed, observed⟩ := release_observations names io atomic released closeHandle native
    action before after result execution
  clear execution followed
  induction observed with
  | nil => exact ResourceAdvance.refl [] _
  | cons step rest ih =>
    rename_i first β operation result middle remaining last
    have frame : ResourceAdvance [] first.world middle.world := by
      cases operation with
      | current | cached | publish _ | retain _ => exact step.1
      | take _ | close _ _ _ _ => exact step.1.1
    exact ResourceAdvance.trans [] _ _ _ frame ih

theorem child_wait_io_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (pid : UInt32) (identity lease : Nat) (child : StdinEffects.ChildState)
    (before after : ResourceState) (observation : RootEffects.Observation)
    (owned : ActiveValid names pid identity lease before child)
    (execution : RootEffects.ChildWait io child before observation after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  cases child with
  | piped child =>
    obtain ⟨same, reaped⟩ := wait_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩
  | stdinClosePending child stdin transferred =>
    obtain ⟨same, reaped⟩ := wait_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩
  | stdinClosed child receipt =>
    obtain ⟨same, reaped⟩ := wait_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩

theorem child_poll_io_refines_reaping
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (native : RootBoundary names io)
    (pid : UInt32) (identity lease : Nat) (child : StdinEffects.ChildState)
    (before after : ResourceState) (observation : RootEffects.Observation)
    (owned : ActiveValid names pid identity lease before child)
    (execution : RootEffects.ChildPoll io child before (some observation) after) :
    observation.pid = pid ∧ after.kernel.rootReaped identity = true := by
  cases child with
  | piped child =>
    obtain ⟨same, reaped⟩ := poll_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩
  | stdinClosePending child stdin transferred =>
    obtain ⟨same, reaped⟩ := poll_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩
  | stdinClosed child receipt =>
    obtain ⟨same, reaped⟩ := poll_io_refines_reaping names io native child observation before after execution
    exact ⟨same.trans owned.1, by simpa only [owned.2.1] using reaped⟩

/- The active-child mutex protects the paired active/cache ghost view. -/
structure LockBoundary (io : MonadSemantics IO ResourceState)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State) where
  enter : Std.Mutex (Option StdinEffects.ChildState) → ResourceState → ResourceState → Prop
  leave : Std.Mutex (Option StdinEffects.ChildState) → ResourceState → ResourceState → Prop
  contents : Std.Mutex (Option StdinEffects.ChildState) → State → Prop
  lock_inv : ∀ {α : Type} {mutex : Std.Mutex (Option StdinEffects.ChildState)}
    {action : Std.AtomicT (Option StdinEffects.ChildState) IO α} {before after result},
    io.execute (mutex.atomically action) before result after → ∃ first last,
      enter mutex before first.world ∧ leave mutex last.world after ∧
      contents mutex first ∧ contents mutex last ∧ atomic.execute action first result last
  try_lock_inv : ∀ {α : Type} {mutex : Std.Mutex (Option StdinEffects.ChildState)}
    {action : Std.AtomicT (Option StdinEffects.ChildState) IO α} {before after result},
    io.execute (mutex.tryAtomically action) before (some result) after → ∃ first last,
      enter mutex before first.world ∧ leave mutex last.world after ∧
      contents mutex first ∧ contents mutex last ∧ atomic.execute action first result last

def SourceAccess (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (before : State) : Prop :=
  (∃ action after result, atomic.execute (StdinEffects.closeInput released closeHandle action) before result after) ∨
    ∃ action after result, atomic.execute (StdinEffects.releaseCached released closeHandle action) before result after

private theorem release_locked_execution
    (io : MonadSemantics IO ResourceState)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) (action : String)
    (before after : ResourceState) (result : StdinEffects.Release)
    (execution : io.execute (StdinEffects.releaseChecked children released closeHandle action)
      before (.ok result) after) :
    ∃ first last, locking.enter children before first.world ∧ locking.leave children last.world after ∧
      locking.contents children first ∧ locking.contents children last ∧
      atomic.execute (tryCatch (StdinEffects.releaseCached released closeHandle action)
        (fun error => pure (.error (.process action (toString error))))) first (.ok result) last := by
  obtain ⟨middle, outcome, locked, returned⟩ := io.bind_inv execution
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  cases unchanged
  cases outcome with
  | none => cases same
  | some actual =>
    change Except.ok result = actual at same
    cases same
    exact locking.try_lock_inv locked

theorem release_mutex_io_refines
    (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names childIO atomic released closeHandle)
    (pid : UInt32) (identity lease : Nat) (action : String)
    (before after : ResourceState) (result : StdinEffects.Release)
    (ownedCell : ∀ first, locking.enter children before first.world →
      locking.contents children first → SourceAccess atomic released closeHandle first →
      Invariant names pid identity lease first)
    (unlock : ∀ last, locking.leave children last after → ResourceAdvance [] last after)
    (execution : io.execute (StdinEffects.releaseChecked children released closeHandle action)
      before (.ok result) after) :
    result.1 = pid ∧ after.retired lease = true := by
  obtain ⟨first, last, entered, left, firstCell, _, ran⟩ :=
    release_locked_execution io atomic locking children released closeHandle action before after result execution
  have ran := catch_error_success atomic catching _ _ _ _ _ ran
  obtain ⟨_, retired⟩ := release_io_refines names childIO atomic released closeHandle native
    pid identity lease action first last (.ok result)
      (ownedCell first entered firstCell (.inr ⟨action, last, .ok result, ran⟩)) ran
  obtain ⟨same, retired⟩ := retired result rfl
  exact ⟨same, (unlock last.world left).retired _ retired⟩

structure ControlInvariant (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic) (pid : UInt32) (identity lease : Nat)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release))
    (closeHandle : IO.FS.Handle → IO (SysResult Unit)) : Prop where
  native : Boundary names childIO atomic released closeHandle
  flush : FlushCloseFrame childIO closeHandle
  owned : ∀ state, locking.contents children state → SourceAccess atomic released closeHandle state →
    Invariant names pid identity lease state
  enter : ∀ before after, locking.enter children before after → ResourceAdvance [] before after
  unlock : ∀ before after, locking.leave children before after → ResourceAdvance [] before after

theorem ControlInvariant.from_history (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic) (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names childIO atomic released closeHandle)
    (exceptions : ExceptionBoundary IO childIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (failureBoundary : FailureBoundary childIO atomic exceptions atomicExceptions released closeHandle)
    (child : IO.Process.Child PipedConfig)
    (initial : ResourceState)
    (histories : ∀ state, locking.contents children state →
      History childIO atomic released closeHandle ⟨initial, some (.piped child), none⟩ state)
    (enter : ∀ before after, locking.enter children before after → ResourceAdvance [] before after)
    (leave : ∀ before after, locking.leave children before after → ResourceAdvance [] before after) :
    ControlInvariant names io childIO atomic locking child.pid (names.child child) (names.stdin child) children released closeHandle := {
  native := native
  flush := failureBoundary.flush
  owned := fun state contents _ => History.from_spawn names childIO atomic released closeHandle native exceptions atomicExceptions failureBoundary child initial state
    (histories state contents)
  enter := enter
  unlock := leave
}

theorem release_mutex_io_frame
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (pid : UInt32) (identity lease : Nat)
    (control : ControlInvariant names io childIO atomic locking pid identity lease children released closeHandle)
    (action : String) (before after : ResourceState) (result : StdinEffects.Release)
    (execution : io.execute (StdinEffects.releaseChecked children released closeHandle action)
      before (.ok result) after) :
    ResourceAdvance [] before after := by
  obtain ⟨first, last, entered, left, _, _, ran⟩ :=
    release_locked_execution io atomic locking children released closeHandle action before after result execution
  have ran := catch_error_success atomic catching _ _ _ _ _ ran
  have frame := release_io_frame names childIO atomic released closeHandle control.native action first last (.ok result) ran
  exact ResourceAdvance.trans [] before first.world after (control.enter before first.world entered)
    (ResourceAdvance.trans [] first.world last.world after frame (control.unlock last.world after left))

structure ReadControlInvariant (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (pid : UInt32) (identity lease : Nat) (mutex : Std.Mutex (Option StdinEffects.ChildState)) : Prop where
  owned : ∀ world state, memory.contents mutex world state →
    ∀ child, state = some child → ActiveValid names pid identity lease world child
  unlock : ∀ before after, memory.leave mutex before after → ResourceAdvance [] before after

theorem ReadControlInvariant.from_history (names : ResourceNames) (io : MonadSemantics IO ResourceState)
    (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (memory : Memory.Boundary (Option StdinEffects.ChildState) ResourceState io)
    (children : Std.Mutex (Option StdinEffects.ChildState))
    (released : Std.Mutex (Option StdinEffects.Release)) (closeHandle : IO.FS.Handle → IO (SysResult Unit))
    (native : Boundary names childIO atomic released closeHandle)
    (exceptions : ExceptionBoundary IO childIO)
    (atomicExceptions : ExceptionBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (failureBoundary : FailureBoundary childIO atomic exceptions atomicExceptions released closeHandle)
    (child : IO.Process.Child PipedConfig)
    (initial : ResourceState)
    (histories : ∀ world active, memory.contents children world active → ∃ cache,
      History childIO atomic released closeHandle ⟨initial, some (.piped child), none⟩ ⟨world, active, cache⟩)
    (leave : ∀ before after, memory.leave children before after → ResourceAdvance [] before after) :
    ReadControlInvariant names io memory child.pid (names.child child) (names.stdin child) children := {
  owned := by
    intro world active contents current same
    obtain ⟨cache, history⟩ := histories world active contents
    have owned := (History.from_spawn names childIO atomic released closeHandle native exceptions atomicExceptions failureBoundary child initial _ history).2
    simpa only [same] using owned
  unlock := leave
}

theorem close_stdin_refines_retirement
    (names : ResourceNames) (io : MonadSemantics IO ResourceState) (childIO : MonadSemantics IO State)
    (atomic : MonadSemantics (Std.AtomicT (Option StdinEffects.ChildState) IO) State)
    (locking : LockBoundary io atomic)
    (catching : CatchBoundary (Std.AtomicT (Option StdinEffects.ChildState) IO) atomic)
    (handle : Handle) (pid : UInt32) (identity lease : Nat)
    (control : handle.ChildReleaseControl (fun children released closeHandle _ =>
      ControlInvariant names io childIO atomic locking pid identity lease children released closeHandle))
    (before after : ResourceState)
    (execution : io.execute handle.closeStdin before (.ok ()) after) : after.retired lease = true := by
  obtain ⟨first, last, _, left, firstCell, _, ran⟩ := locking.lock_inv execution
  have ran := catch_error_success atomic catching _ _ _ _ _ ran
  have retired := (close_input_io_refines names childIO atomic _ _ control.native control.flush
    pid identity lease "close stdin" first last (.ok ())
    (control.owned first firstCell (.inl ⟨"close stdin", last, .ok (), ran⟩)) ran).2 rfl
  exact (control.unlock last.world after left).retired lease retired

end Process.ChildRetirement
