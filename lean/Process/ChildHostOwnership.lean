module

public import Process.Ownership
public import ProcessGuard.ChildHost
import all ProcessGuard.ChildHost
import all Process.Effect
import all ProcessGuard.Posix
import all ProcessGuard.Posix.Constants
import all Init.System.IO

public section

namespace Process.ChildHostOwnership

open Process.Effect ProcessGuard ProcessGuard.Posix

theorem gate_step_accepts_byte (timeout : Nat) (state : Option UInt64)
    (trace : List (Event GateEffects.Operation))
    (execution : Executes (GateEffects.step timeout state) trace (.inl (.ok ()))) :
    ∃ bytes, bytes.data[0]? = some childHostGateByte ∧
      (⟨_, GateEffects.Operation.read, .ok bytes⟩ : Event GateEffects.Operation) ∈ trace := by
  cases state with
  | none =>
      cases execution with
      | call execution =>
          rename_i remaining result
          cases result <;> cases execution
  | some deadline =>
      cases execution with
      | call execution =>
          rename_i remaining clock
          cases clock with
          | error error => cases execution
          | ok now =>
              dsimp only at execution
              split at execution
              · cases execution
              · cases execution with
                | call execution =>
                    rename_i remaining polled
                    cases polled with
                    | error error =>
                        dsimp only at execution
                        split at execution <;> cases execution
                    | ok events =>
                        dsimp only at execution
                        split at execution
                        · cases execution
                        · split at execution
                          · cases execution with
                            | call execution =>
                                rename_i remaining read
                                cases read with
                                | error error =>
                                    dsimp only at execution
                                    split at execution <;> cases execution
                                | ok bytes =>
                                    dsimp only at execution
                                    split at execution
                                    · cases execution
                                    · rename_i byte selected
                                      split at execution
                                      · rename_i accepted
                                        cases execution
                                        have same : byte = childHostGateByte := by simpa using accepted
                                        exact ⟨bytes, same ▸ selected, by simp⟩
                                      · cases execution
                          · cases execution

theorem gate_accepts_byte (timeout : Nat) (state : Option UInt64)
    (trace : List (Event GateEffects.Operation))
    (execution : (GateEffects.machine timeout).Executes state trace (.ok ())) :
    ∃ bytes, bytes.data[0]? = some childHostGateByte ∧
      (⟨_, GateEffects.Operation.read, .ok bytes⟩ : Event GateEffects.Operation) ∈ trace := by
  generalize resultEq : (Except.ok () : SysResult Unit) = result at execution
  induction execution with
  | done execution =>
      cases resultEq
      exact gate_step_accepts_byte timeout _ _ execution
  | next first rest ih =>
      obtain ⟨bytes, selected, member⟩ := ih resultEq
      exact ⟨bytes, selected, List.mem_append_right _ member⟩

theorem observed_member {Op : Type → Type} {world : Type}
    (meaning : ∀ {α}, world → Op α → α → world → Prop)
    (before after : world) (trace : List (Event Op)) (event : Event Op)
    (observed : Observes meaning before trace after) (member : event ∈ trace) :
    ∃ first last, meaning first event.operation event.result last := by
  induction observed with
  | nil => simp at member
  | cons observed rest ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, _, observed⟩
      · exact ih member

private theorem await_gate_io_reads_release (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (timeout : Nat) (before after : world)
    (execution : io.execute (ProcessGuard.awaitGate timeout) before (.ok ()) after) :
    ∃ readBefore readAfter bytes,
      io.execute (Posix.read 0 1) readBefore (.ok bytes) readAfter ∧
      bytes.data[0]? = some (1 : UInt8) := by
  obtain ⟨finished, checked, ran, returned⟩ := io.bind_inv execution
  obtain ⟨same, unchanged⟩ := io.pure_inv returned
  obtain ⟨trace, followed, observed⟩ := Machine.interpret_refines io runtime
    (fun before operation result after => io.execute (GateEffects.invoke operation) before result after)
    (GateEffects.machine timeout) GateEffects.invoke (fun ran => ran)
    none before finished checked ran
  rw [← same] at followed
  obtain ⟨bytes, accepted, member⟩ := gate_accepts_byte timeout none trace followed
  obtain ⟨readBefore, readAfter, read⟩ := observed_member _ before finished trace _ observed member
  exact ⟨readBefore, readAfter, bytes, read, accepted⟩

/-- Successful gate waiting contains an actual stdin read of the release byte. -/
theorem gate_io_accepts_byte (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (timeout : Nat) (before after : world)
    (execution : io.execute (do return (← GateEffects.checked timeout).val) before (.ok ()) after) :
    ∃ readBefore readAfter bytes,
      io.execute (Native.readRaw 0 1) readBefore (.ok bytes) readAfter ∧
      bytes.data[0]? = some (1 : UInt8) := by
  obtain ⟨first, last, bytes, read, accepted⟩ :=
    await_gate_io_reads_release io runtime timeout before after execution
  exact ⟨first, last, bytes, read, accepted⟩

private def ExecutesCommand (command : Command) : {α : Type} → ChildHostOperation α → Prop
  | _, .exec actual => actual = command
  | _, _ => False

private theorem exec_program_invocation (options : ChildHostOptions) (command : Command)
    (trace : List (Event ChildHostOperation))
    (invocation : InvokesWhere (ExecutesCommand command) (childHostProgram options) trace) :
    command = options.command ∧
      (⟨_, ChildHostOperation.gate options.startupTimeoutMs, .ok ()⟩ : Event ChildHostOperation) ∈ trace := by
  unfold childHostProgram at invocation
  cases invocation with
  | here impossible => cases impossible
  | step invocation =>
    cases invocation with
    | here impossible => cases impossible
    | step invocation =>
      rename_i afterPid pid
      cases invocation with
      | here impossible => cases impossible
      | step invocation =>
        rename_i afterGroup established
        cases established with
        | error error =>
          cases invocation with
          | here impossible => cases impossible
          | step invocation => cases invocation
        | ok done =>
          cases done
          cases invocation with
          | here impossible => cases impossible
          | step invocation =>
            rename_i afterGroup group
            dsimp only at invocation
            split at invocation
            · cases invocation with
              | here impossible => cases impossible
              | step invocation => cases invocation
            · cases invocation with
              | here impossible => cases impossible
              | step invocation =>
                rename_i afterPublication published
                cases published with
                | error error =>
                  cases invocation with
                  | here impossible => cases impossible
                  | step invocation => cases invocation
                | ok ready =>
                  cases invocation with
                  | here impossible => cases impossible
                  | step invocation =>
                    rename_i afterGate gated
                    cases gated with
                    | error error =>
                      cases invocation with
                      | here impossible => cases impossible
                      | step invocation =>
                        cases invocation with
                        | here impossible => cases impossible
                        | step invocation => cases invocation
                    | ok done =>
                      cases done
                      cases invocation with
                      | here impossible => cases impossible
                      | step invocation =>
                        rename_i afterRelease released
                        cases released with
                        | error error =>
                          cases invocation with
                          | here impossible => cases impossible
                          | step invocation => cases invocation
                        | ok done =>
                          cases done
                          unfold executeChildProgram at invocation
                          cases invocation with
                          | here impossible => cases impossible
                          | step invocation =>
                            cases invocation with
                            | here selected => exact ⟨selected.symm, by simp⟩
                            | step invocation =>
                              rename_i afterExec result
                              cases result with
                              | ok done => cases invocation
                              | error error =>
                                cases invocation with
                                | here impossible => cases impossible
                                | step invocation => cases invocation

private def WorkloadPrefix (io : MonadSemantics IO world) (options : ChildHostOptions)
    (command : Command) (before after : world) : Prop :=
  ∃ trace, InvokesWhere (ExecutesCommand command) (childHostProgram options) trace ∧
    Observes (fun first operation result last => io.execute (invokeChildHost operation) first result last)
      before trace after

/-- The actual host program at its exec call, including exec calls that never return. -/
def WorkloadInvocation (io : MonadSemantics IO world) (options : ChildHostOptions)
    (command : Command) (before after : world) : Prop :=
  WorkloadPrefix io options command before after

theorem workload_invocation_reads_release (io : MonadSemantics IO world)
    (runtime : Machine.LoopBoundary io) (options : ChildHostOptions)
    (command : Command) (before after : world)
    (invocation : WorkloadInvocation io options command before after) :
    command = options.command ∧ ∃ readBefore readAfter bytes,
      io.execute (Native.readRaw 0 1) readBefore (.ok bytes) readAfter ∧
      bytes.data[0]? = some (1 : UInt8) := by
  obtain ⟨trace, called, observed⟩ := invocation
  obtain ⟨same, accepted⟩ := exec_program_invocation options command trace called
  obtain ⟨first, last, gated⟩ := observed_member _ before after trace _ observed accepted
  exact ⟨same, gate_io_accepts_byte io runtime options.startupTimeoutMs first last gated⟩

structure NativeFrames (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (relation : world → world → Prop) : Prop where
  opened : ∀ path flags mode, partialIO.Frames relation (Native.openRaw path flags mode)
  openAt : ∀ directory name flags mode, partialIO.Frames relation (Native.openAtRaw directory name flags mode)
  stat : ∀ descriptor, partialIO.Frames relation (Native.fstatRaw descriptor)
  owner : partialIO.Frames relation Native.geteuidRaw
  chmod : ∀ descriptor mode, partialIO.Frames relation (Native.fchmodRaw descriptor mode)
  close : ∀ descriptor, partialIO.Frames relation (Native.closeRaw descriptor)
  read : ∀ descriptor maximum, partialIO.Frames relation (Native.readRaw descriptor maximum)
  write : ∀ descriptor bytes offset count, partialIO.Frames relation (Native.writeRaw descriptor bytes offset count)
  sync : ∀ descriptor, partialIO.Frames relation (Native.fsyncRaw descriptor)
  unlink : ∀ directory name flags, partialIO.Frames relation (Native.unlinkAtRaw directory name flags)
  link : ∀ oldDirectory oldName newDirectory newName flags,
    partialIO.Frames relation (Native.linkAtRaw oldDirectory oldName newDirectory newName flags)
  poll : ∀ descriptor events timeout, partialIO.Frames relation (Native.pollRaw descriptor events timeout)
  clock : partialIO.Frames relation (liftM IO.monoMsNow)
  mask : ∀ mask, partialIO.Frames relation (Native.umaskRaw mask)
  processId : partialIO.Frames relation (liftM IO.Process.getPID)
  processGroup : partialIO.Frames relation Native.getpgrpRaw
  setGroup : ∀ pid group, partialIO.Frames relation (Native.setpgidRaw pid group)
  stderr : partialIO.Frames relation IO.getStderr
  stderrWrite : ∀ before after stream, io.execute IO.getStderr before stream after →
    ∀ message, partialIO.Frames relation (stream.putStr message)

/-- The read endpoint is the stdin control pipe of this child-host process. -/
def NoReleaseRead (io : MonadSemantics IO world) : Prop :=
  ∀ before after bytes, io.execute (Native.readRaw 0 1) before (.ok bytes) after →
    bytes.data[0]? ≠ some (1 : UInt8)

private def FilteredSafe {Op : Type → Type} (frames : ∀ {α}, Op α → Prop)
    (allowed : ∀ {α}, Op α → α → Prop) : Program Op β → Prop
  | .done _ => True
  | .call operation next => frames operation ∧
      ∀ result, allowed operation result → FilteredSafe frames allowed (next result)

private theorem filtered_interpret_frames {Op : Type → Type}
    (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (invoke : ∀ {α}, Op α → IO α) (allowed : ∀ {α}, Op α → α → Prop)
    (returns : ∀ {α} (operation : Op α) before after result,
      io.execute (invoke operation) before result after → allowed operation result)
    (root program : Program Op β)
    (certify : ∀ value, (∃ trace, Executes program trace value) → ∃ trace, Executes root trace value)
    (safe : FilteredSafe (fun operation => partialIO.Frames relation (invoke operation)) allowed program) :
    partialIO.Frames relation (Program.interpretFrom invoke root program certify) := by
  induction program with
  | done result => exact PrefixSemantics.Frames.pure partialIO relation reflexive _
  | call operation next ih =>
      intro before after progressed
      rcases partialIO.bind_inv progressed with stopped | ⟨middle, result, ran, continued⟩
      · exact safe.1 before after stopped
      · exact transitive before middle after (safe.1 before middle (partialIO.returned ran))
          (ih result _ (safe.2 result (returns operation before middle result ran)) middle after continued)

private def GateMayReturn : {α : Type} → ChildHostOperation α → α → Prop
  | _, .gate _, result => result ≠ .ok ()
  | _, _, _ => True

section Frames

variable {world : Type} (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
  (relation : world → world → Prop) (reflexive : ∀ state, relation state state)
  (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
  (native : NativeFrames io partialIO relation)

include reflexive in
private theorem pure_frames (value : α) : partialIO.Frames relation (pure value : IO α) :=
  PrefixSemantics.Frames.pure partialIO relation reflexive value

include transitive in
private theorem bind_frames (action : IO α) (next : α → IO β)
    (first : partialIO.Frames relation action) (rest : ∀ value, partialIO.Frames relation (next value)) :
    partialIO.Frames relation (action >>= next) :=
  PrefixSemantics.Frames.bind partialIO relation transitive action next first rest

include reflexive transitive in
private theorem discard_frames (action : IO α) (frame : partialIO.Frames relation action) :
    partialIO.Frames relation (discard action) := by
  apply bind_frames io partialIO relation transitive _ _ frame
  intro result
  exact pure_frames io partialIO relation reflexive _

include reflexive transitive native

omit transitive in
private theorem close_frames (descriptor : Fd) : partialIO.Frames relation (Posix.close descriptor) := by
  unfold Posix.close
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.close descriptor

omit transitive in
private theorem read_frames (descriptor : Fd) (maximum : UInt32) :
    partialIO.Frames relation (Posix.read descriptor maximum) := by
  unfold Posix.read
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.read descriptor maximum

omit transitive in
private theorem unlink_frames (directory : Fd) (name : String) :
    partialIO.Frames relation (Posix.unlinkAt directory name) := by
  unfold Posix.unlinkAt
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.unlink directory name 0

private theorem stat_frames (descriptor : Fd) : partialIO.Frames relation (fstat descriptor) := by
  unfold fstat
  apply bind_frames io partialIO relation transitive _ _ (native.stat descriptor)
  intro result
  cases result <;> exact pure_frames io partialIO relation reflexive _

private theorem poll_frames (descriptor : Fd) (timeout : UInt32) :
    partialIO.Frames relation (pollOne descriptor timeout) := by
  unfold pollOne
  split
  · exact pure_frames io partialIO relation reflexive _
  · apply bind_frames io partialIO relation transitive _ _ (native.poll _ _ _)
    intro result
    cases result <;> exact pure_frames io partialIO relation reflexive _

private theorem clock_frames : partialIO.Frames relation monotonicMilliseconds := by
  unfold monotonicMilliseconds
  apply bind_frames io partialIO relation transitive _ _ native.clock
  intro now
  split <;> exact pure_frames io partialIO relation reflexive _

private theorem gate_frames (runtime : Machine.PrefixLoopBoundary io partialIO) (timeout : Nat) :
    partialIO.Frames relation (awaitGate timeout) := by
  unfold awaitGate
  apply bind_frames io partialIO relation transitive
  · apply Machine.interpret_frames io partialIO runtime relation reflexive transitive
    intro state
    cases state with
    | none => exact ⟨clock_frames io partialIO relation reflexive transitive native, fun _ => trivial⟩
    | some deadline =>
        refine ⟨clock_frames io partialIO relation reflexive transitive native, ?_⟩
        intro result
        cases result with
        | error error => trivial
        | ok now =>
            dsimp only [GateEffects.machine, GateEffects.step, Program.All]
            split
            · trivial
            · refine ⟨poll_frames io partialIO relation reflexive transitive native _ _, ?_⟩
              intro result
              cases result with
              | error error => trivial
              | ok events =>
                  dsimp only
                  split
                  · trivial
                  · split
                    · exact ⟨read_frames io partialIO relation reflexive native
                        (UInt32.ofNat defaultControlFd) 1, fun _ => trivial⟩
                    · trivial
  · intro checked
    exact pure_frames io partialIO relation reflexive _

omit reflexive in
private theorem diagnostic_frames (message : String) :
    partialIO.Frames relation (IO.eprintln message) := by
  unfold IO.eprintln IO.eprint
  intro before after progressed
  rcases partialIO.bind_inv progressed with stopped | ⟨middle, stream, obtained, written⟩
  · exact native.stderr before after stopped
  · exact transitive before middle after
      (native.stderr before middle (partialIO.returned obtained))
      (native.stderrWrite before middle stream obtained _ middle after written)

omit transitive in
private theorem chmod_frames (descriptor : Fd) : partialIO.Frames relation (fchmod600 descriptor) := by
  unfold fchmod600
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.chmod _ _

omit transitive in
private theorem sync_frames (descriptor : Fd) : partialIO.Frames relation (fsync descriptor) := by
  unfold fsync
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.sync _

omit transitive in
private theorem output_frames (directory : Fd) (name : String) :
    partialIO.Frames relation (openPrivateOutputAt directory name) := by
  unfold openPrivateOutputAt
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.openAt _ _ _ _

omit transitive in
private theorem link_frames (directory : Fd) (name : String) (target : Fd) (newName : String) :
    partialIO.Frames relation (linkAtNoReplace directory name target newName) := by
  unfold linkAtNoReplace
  split
  · exact pure_frames io partialIO relation reflexive _
  · exact native.link _ _ _ _ _

private theorem empty_frames (descriptor : Fd) :
    partialIO.Frames relation (validatePrivateEmptyFile descriptor) := by
  unfold validatePrivateEmptyFile
  split
  · exact pure_frames io partialIO relation reflexive _
  · apply bind_frames io partialIO relation transitive _ _
      (stat_frames io partialIO relation reflexive transitive native descriptor)
    intro result
    cases result with
    | error error => exact pure_frames io partialIO relation reflexive _
    | ok stat =>
        apply bind_frames io partialIO relation transitive _ _ native.owner
        intro owner
        split <;> exact pure_frames io partialIO relation reflexive _

private theorem exact_file_frames (descriptor : Fd) (identity : FileIdentity) (size : UInt64) :
    partialIO.Frames relation (validateExactPrivateFile descriptor identity size) := by
  unfold validateExactPrivateFile validateExactOwnedFileMode
  split
  · exact pure_frames io partialIO relation reflexive _
  · apply bind_frames io partialIO relation transitive _ _
      (stat_frames io partialIO relation reflexive transitive native descriptor)
    intro result
    cases result with
    | error error => exact pure_frames io partialIO relation reflexive _
    | ok stat =>
        apply bind_frames io partialIO relation transitive _ _ native.owner
        intro owner
        split <;> exact pure_frames io partialIO relation reflexive _

private theorem directory_frames (path : String) :
    partialIO.Frames relation (openPrivateDirectory path) := by
  unfold openPrivateDirectory openPrivateDirectoryWithIdentity openPath
  apply bind_frames io partialIO relation transitive
  · apply bind_frames io partialIO relation transitive
    · split
      · exact pure_frames io partialIO relation reflexive _
      · exact native.opened _ _ _
    · intro result
      cases result with
      | error error => exact pure_frames io partialIO relation reflexive _
      | ok descriptor =>
          unfold validateOpenedPrivateDirectory validatePrivateDirectoryDescriptor
          apply bind_frames io partialIO relation transitive
          · apply bind_frames io partialIO relation transitive _ _
              (stat_frames io partialIO relation reflexive transitive native descriptor)
            intro result
            cases result with
            | error error => exact pure_frames io partialIO relation reflexive _
            | ok stat =>
                apply bind_frames io partialIO relation transitive _ _ native.owner
                intro owner
                split <;> exact pure_frames io partialIO relation reflexive _
          · intro result
            cases result with
            | ok identity => exact pure_frames io partialIO relation reflexive _
            | error error =>
                unfold closeThenError closeIgnoringErrors
                apply bind_frames io partialIO relation transitive
                · apply bind_frames io partialIO relation transitive _ _ (native.close _)
                  intro result
                  exact pure_frames io partialIO relation reflexive _
                · intro result
                  exact pure_frames io partialIO relation reflexive _
  · intro result
    cases result <;> exact pure_frames io partialIO relation reflexive _

private theorem input_frames (directory : Fd) (name : String) (maximum : UInt64) :
    partialIO.Frames relation (openPrivateInputAt directory name maximum) := by
  unfold openPrivateInputAt
  apply bind_frames io partialIO relation transitive
  · apply Program.interpret_frames io partialIO relation reflexive transitive
    unfold PrivateInputEffects.program
    split
    · trivial
    · refine ⟨native.openAt _ _ _ _, ?_⟩
      intro opened
      cases opened with
      | error error => trivial
      | ok descriptor =>
          refine ⟨stat_frames io partialIO relation reflexive transitive native _, ?_⟩
          intro observed
          cases observed with
          | error error => exact ⟨native.close _, fun _ => trivial⟩
          | ok stat =>
              refine ⟨native.owner, ?_⟩
              intro owner
              dsimp only
              split
              · trivial
              · exact ⟨native.close _, fun _ => trivial⟩
  · intro checked
    exact pure_frames io partialIO relation reflexive _

private theorem write_frames (runtime : Machine.PrefixLoopBoundary io partialIO)
    (descriptor : Fd) (bytes : ByteArray) : partialIO.Frames relation (writeAll descriptor bytes) := by
  unfold writeAll
  split
  · exact pure_frames io partialIO relation reflexive _
  · apply bind_frames io partialIO relation transitive
    · apply Machine.interpret_frames io partialIO runtime relation reflexive transitive
      intro offset
      dsimp only [WriteEffects.machine, WriteEffects.step]
      split
      · trivial
      · refine ⟨native.write _ _ _ _, ?_⟩
        intro result
        cases result with
        | error error => dsimp only; split <;> trivial
        | ok count =>
            dsimp only
            split
            · trivial
            · split <;> trivial
    · intro checked
      exact pure_frames io partialIO relation reflexive _

private theorem remove_frames (runtime : Machine.PrefixLoopBoundary io partialIO)
    (directory : Fd) (name : String) : partialIO.Frames relation (removeReadyTemporary directory name) := by
  unfold removeReadyTemporary
  apply bind_frames io partialIO relation transitive
  · apply Machine.interpret_frames io partialIO runtime relation reflexive transitive
    intro state
    exact ⟨unlink_frames io partialIO relation reflexive native directory name, fun _ => trivial⟩
  · intro checked
    exact pure_frames io partialIO relation reflexive _

private theorem read_temporary_frames (runtime : Machine.PrefixLoopBoundary io partialIO)
    (descriptor : Fd) (expected : Nat) (accumulator : ByteArray) :
    partialIO.Frames relation (readReadyTemporaryBytes descriptor expected accumulator) := by
  unfold readReadyTemporaryBytes
  apply bind_frames io partialIO relation transitive
  · apply Machine.interpret_frames io partialIO runtime relation reflexive transitive
    intro state
    dsimp only [ReadyRetryEffects.readMachine]
    split
    · trivial
    · exact ⟨read_frames io partialIO relation reflexive native _ _, fun _ => trivial⟩
  · intro checked
    exact pure_frames io partialIO relation reflexive _

variable (runtime : Machine.PrefixLoopBoundary io partialIO)
  (exceptions : ExceptionBoundary IO io)
  (catching : PrefixCatchBoundary IO io partialIO exceptions)

include catching

private theorem report_frames (message : String) :
    partialIO.Frames relation (bestEffortError message) := by
  unfold bestEffortError
  apply PrefixSemantics.Frames.catching partialIO exceptions catching relation transitive
  · exact diagnostic_frames io partialIO relation transitive native message
  · intro error
    exact pure_frames io partialIO relation reflexive _

omit native in
private theorem hook_frames (temporary : String) :
    partialIO.Frames relation (runReadyPublicationHook (fun _ => pure (.ok ())) temporary) := by
  unfold runReadyPublicationHook
  apply PrefixSemantics.Frames.catching partialIO exceptions catching relation transitive
  · exact pure_frames io partialIO relation reflexive _
  · intro error
    exact pure_frames io partialIO relation reflexive _

include runtime

private theorem prepare_frames (descriptor : Fd) (temporary : String) (payload : ByteArray) :
    partialIO.Frames relation (prepareReadyTemporary descriptor temporary payload {}) := by
  have pureSafe {α : Type} (value : α) := pure_frames io partialIO relation reflexive value
  have bindSafe {α β : Type} := bind_frames io partialIO relation transitive (α := α) (β := β)
  have chmodSafe := chmod_frames io partialIO relation reflexive native
  have emptySafe := empty_frames io partialIO relation reflexive transitive native
  have hookSafe := hook_frames io partialIO relation reflexive transitive exceptions catching
  have writeSafe := write_frames io partialIO relation reflexive transitive native runtime
  have syncSafe := sync_frames io partialIO relation reflexive native
  have closeSafe := close_frames io partialIO relation reflexive native
  unfold prepareReadyTemporary finishReadyTemporary
  repeat' first
    | with_reducible exact pureSafe _
    | with_reducible exact chmodSafe _
    | with_reducible exact emptySafe _
    | with_reducible exact hookSafe _
    | with_reducible exact writeSafe _ _
    | with_reducible exact syncSafe _
    | with_reducible exact closeSafe _
    | with_reducible apply bindSafe
    | split
    | intro

omit catching in
private theorem verify_frames (directory : Fd) (temporary : String)
    (identity : FileIdentity) (payload : ByteArray) :
    partialIO.Frames relation (verifyReadyTemporary directory temporary identity payload) := by
  have pureSafe {α : Type} (value : α) := pure_frames io partialIO relation reflexive value
  have bindSafe {α β : Type} := bind_frames io partialIO relation transitive (α := α) (β := β)
  have inputSafe := input_frames io partialIO relation reflexive transitive native
  have exactSafe := exact_file_frames io partialIO relation reflexive transitive native
  have readSafe := read_temporary_frames io partialIO relation reflexive transitive native runtime
  have closeSafe := close_frames io partialIO relation reflexive native
  unfold verifyReadyTemporary
  repeat' first
    | with_reducible exact pureSafe _
    | with_reducible exact inputSafe _ _ _
    | with_reducible exact exactSafe _ _ _
    | with_reducible exact readSafe _ _ _
    | with_reducible exact closeSafe _
    | with_reducible apply bindSafe
    | split
    | intro

private theorem publish_frames (path : String) (pid : Pid) :
    partialIO.Frames relation (publishReady path pid) := by
  have pureSafe {α : Type} (value : α) := pure_frames io partialIO relation reflexive value
  have bindSafe {α β : Type} := bind_frames io partialIO relation transitive (α := α) (β := β)
  have directorySafe := directory_frames io partialIO relation reflexive transitive native
  have outputSafe := output_frames io partialIO relation reflexive native
  have prepareSafe := prepare_frames io partialIO relation reflexive transitive native runtime exceptions catching
  have hookSafe := hook_frames io partialIO relation reflexive transitive exceptions catching
  have verifySafe := verify_frames io partialIO relation reflexive transitive native runtime
  have linkSafe := link_frames io partialIO relation reflexive native
  have removeSafe := remove_frames io partialIO relation reflexive transitive native runtime
  have closeSafe := close_frames io partialIO relation reflexive native
  have reportSafe := report_frames io partialIO relation reflexive transitive native exceptions catching
  have discardSafe {α : Type} := discard_frames io partialIO relation reflexive transitive (α := α)
  unfold publishReady publishReadyOwnedWithHooks
  dsimp only
  repeat' first
    | with_reducible exact pureSafe _
    | with_reducible exact directorySafe _
    | with_reducible exact outputSafe _ _
    | with_reducible exact prepareSafe _ _ _
    | with_reducible exact hookSafe _
    | with_reducible exact verifySafe _ _ _ _
    | with_reducible exact linkSafe _ _ _ _
    | with_reducible exact removeSafe _ _
    | with_reducible exact closeSafe _
    | with_reducible exact reportSafe _
    | with_reducible apply discardSafe
    | with_reducible apply bindSafe
    | split
    | intro

omit catching in
private theorem release_frames (ready : PublishedReady) :
    partialIO.Frames relation ready.release := by
  have pureSafe {α : Type} (value : α) := pure_frames io partialIO relation reflexive value
  have bindSafe {α β : Type} := bind_frames io partialIO relation transitive (α := α) (β := β)
  have removeSafe := remove_frames io partialIO relation reflexive transitive native runtime
  have closeSafe := close_frames io partialIO relation reflexive native
  unfold PublishedReady.release
  repeat' first
    | with_reducible exact pureSafe _
    | with_reducible exact removeSafe _ _
    | with_reducible exact closeSafe _
    | with_reducible apply bindSafe
    | split
    | intro

omit runtime catching in
private theorem establish_group_frames (pid : Pid) :
    partialIO.Frames relation (establishOwnProcessGroup pid) := by
  have pureSafe {α : Type} (value : α) := pure_frames io partialIO relation reflexive value
  have bindSafe {α β : Type} := bind_frames io partialIO relation transitive (α := α) (β := β)
  unfold establishOwnProcessGroup setpgid getpgrp
  repeat' first
    | with_reducible exact pureSafe _
    | exact native.setGroup _ _
    | exact native.processGroup
    | with_reducible apply bindSafe
    | split
    | intro

omit runtime catching in
private theorem mask_frames : partialIO.Frames relation setPrivateUmask := by
  unfold setPrivateUmask
  apply bind_frames io partialIO relation transitive _ _ (native.mask _)
  intro result
  exact pure_frames io partialIO relation reflexive _

private theorem host_filtered_safe (options : ChildHostOptions) :
    FilteredSafe (fun operation => partialIO.Frames relation (invokeChildHost operation))
      GateMayReturn (childHostProgram options) := by
  unfold childHostProgram
  refine ⟨mask_frames io partialIO relation reflexive transitive native, ?_⟩
  intro result permitted
  refine ⟨native.processId, ?_⟩
  intro pid permitted
  refine ⟨establish_group_frames io partialIO relation reflexive transitive native pid, ?_⟩
  intro established permitted
  cases established with
  | error error =>
      exact ⟨report_frames io partialIO relation reflexive transitive native exceptions catching _,
        fun _ _ => trivial⟩
  | ok result =>
      cases result
      refine ⟨native.processGroup, ?_⟩
      intro group permitted
      dsimp only
      split
      · exact ⟨report_frames io partialIO relation reflexive transitive native exceptions catching _,
          fun _ _ => trivial⟩
      · refine ⟨publish_frames io partialIO relation reflexive transitive native runtime exceptions catching _ _, ?_⟩
        intro published permitted
        cases published with
        | error error =>
            exact ⟨report_frames io partialIO relation reflexive transitive native exceptions catching _,
              fun _ _ => trivial⟩
        | ok ready =>
            refine ⟨gate_frames io partialIO relation reflexive transitive native runtime _, ?_⟩
            intro gated permitted
            cases gated with
            | ok result => exact False.elim (permitted (by cases result; rfl))
            | error error =>
                refine ⟨release_frames io partialIO relation reflexive transitive native runtime _, ?_⟩
                intro released permitted
                exact ⟨report_frames io partialIO relation reflexive transitive native exceptions catching _,
                  fun _ _ => trivial⟩

/-- Every finite pre-release execution preserves each individually framed native invariant. -/
theorem host_no_release_frames (loops : Machine.LoopBoundary io)
    (blocked : NoReleaseRead io) (options : ChildHostOptions) :
    partialIO.Frames relation (runChildHost options) := by
  have permitted : ∀ {α} (operation : ChildHostOperation α) before after result,
      io.execute (invokeChildHost operation) before result after → GateMayReturn operation result := by
    intro α operation before after result execution
    cases operation with
    | gate timeout =>
        intro accepted
        cases accepted
        obtain ⟨first, last, bytes, read, accepted⟩ :=
          await_gate_io_reads_release io loops timeout before after execution
        exact blocked first last bytes read accepted
    | _ => trivial
  unfold runChildHost
  apply bind_frames io partialIO relation transitive
  · exact filtered_interpret_frames io partialIO relation reflexive transitive
      invokeChildHost GateMayReturn permitted (childHostProgram options) (childHostProgram options) _
      (host_filtered_safe io partialIO relation reflexive transitive native runtime exceptions catching options)
  · intro checked
    exact pure_frames io partialIO relation reflexive _

end Frames

/-- Kernel identities remain distinct when operating-system PID numbers are reused. -/
structure HostView (world : Type) where
  kernel : world → Ownership.KernelState
  workloadStarted : world → Nat → Bool
  livingDescendant : world → Nat → Nat → Bool
  groupMember : world → Nat → Nat → Bool

def HostView.Unstarted (view : HostView world) (root : Nat) (state : world) : Prop :=
  view.workloadStarted state root = false ∧
    ∀ descendant, view.livingDescendant state root descendant = false

def HostView.PreservesUnstarted (view : HostView world) (root : Nat)
    (before after : world) : Prop :=
  view.Unstarted root before → view.Unstarted root after

/-- Native membership observations for the exact managed root's group. -/
structure NativeGroupMembership (view : HostView world) (root : Nat) : Prop where
  alive : ∀ state, (view.kernel state).groupAlive root = true →
    ∃ member, view.groupMember state root member = true
  reaped : ∀ state, (view.kernel state).rootReaped root = true →
    view.groupMember state root root = false

/--
An environmental exclusion of unrelated group members. `setpgid` alone does not
establish this: another process in the same session can join the group.
-/
structure GroupIsolation (view : HostView world) (root : Nat) : Prop where
  lineage : ∀ state member, view.groupMember state root member = true →
    member = root ∨ view.livingDescendant state root member = true

/-- A freshly spawned host cannot execute the workload or create descendants before release. -/
theorem host_pre_gate_unstarted (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (view : HostView world) (root : Nat)
    (native : NativeFrames io partialIO (view.PreservesUnstarted root))
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io)
    (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (loops : Machine.LoopBoundary io) (blocked : NoReleaseRead io)
    (options : ChildHostOptions) (before after : world)
    (freshlySpawned : view.Unstarted root before)
    (progressed : partialIO.progress (runChildHost options) before after) :
    view.Unstarted root after := by
  exact host_no_release_frames io partialIO (view.PreservesUnstarted root)
    (fun _ safe => safe) (fun _ _ _ first second safe => second (first safe))
    native runtime exceptions catching loops blocked options before after progressed freshlySpawned

/-- An isolated unreleased host's exact group is empty once its root is reaped. -/
theorem host_pre_gate_reaped_group_absent (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (view : HostView world) (root : Nat)
    (native : NativeFrames io partialIO (view.PreservesUnstarted root))
    (membership : NativeGroupMembership view root)
    (isolation : GroupIsolation view root)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io)
    (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (loops : Machine.LoopBoundary io) (blocked : NoReleaseRead io)
    (options : ChildHostOptions) (before after : world)
    (freshlySpawned : view.Unstarted root before)
    (progressed : partialIO.progress (runChildHost options) before after)
    (reaped : (view.kernel after).rootReaped root = true) :
    (view.kernel after).groupAlive root = false := by
  have unstarted := host_pre_gate_unstarted io partialIO view root native runtime exceptions catching
    loops blocked options before after freshlySpawned progressed
  cases alive : (view.kernel after).groupAlive root
  · rfl
  · obtain ⟨member, present⟩ := membership.alive after alive
    rcases isolation.lineage after member present with rfl | descendant
    · rw [membership.reaped after reaped] at present
      cases present
    · rw [unstarted.2 member] at descendant
      cases descendant

end Process.ChildHostOwnership
