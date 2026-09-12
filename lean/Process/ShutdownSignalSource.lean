module

public import Process.ArrayEntrySource
public import Process.GroupSignalSource
import all ProcessGuard.Supervisor
import all Process.SupervisorRetention
import all Process.RegistryLease
import all Process.RegistryRetention
import all Process.GroupSignalSource
import all Init.System.IO

public section

noncomputable section

namespace Process.ShutdownSignalSource

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Ownership Process.RegistryRetention

private def body (state : SupervisorState) (kind : GroupSignal) (entry : BoundProcessGroup)
    (_ : entry ∈ state.registrations.confirmed) (_ : PUnit) : IO (ForInStep PUnit) := do
  let requested : ManagedSignal := match kind with | .term => .term | .kill => .kill
  let sent ← (GroupEffects.signalProgram state.registrations entry.token requested).interpret GroupEffects.invoke
  match sent.val with
  | .ok () => pure ()
  | .error error =>
    reportErrno
      ("process-guard: could not signal registered group " ++ toString entry.processGroup.value) error
  pure (.yield ())

private theorem source_is_signal_targets (state : SupervisorState) (kind : GroupSignal) :
    signalTargets state kind = (do
      signalOnePidfdGroup "daemon group" state.registrations.daemonPgid state.daemonGroupHandle kind
      let _ ← Array.forIn' state.registrations.confirmed () (body state kind)
      pure ()) := by
  rfl

def targets (state : SupervisorState) (kind : GroupSignal) : IO Unit := signalTargets state kind

private theorem diagnostic_retains
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (message : String) (error : Errno) (before after : Settlement.ResourceState)
    (returned : Unit) (held : Fd) (lease : Nat) (live : LiveLease before.kernel held lease)
    (execution : (io .server).execute (reportErrno message error) before returned after) :
    LiveLease after.kernel held lease :=
  SupervisorRetention.diagnostic_retains transport.base (io .server) transport.errors Settlement.ResourceState.kernel
    transport.directories transport.stderr transport.ambient _ before after returned held lease live execution

private theorem one_retains
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (description : String) (group : Pgid) (descriptor : Fd) (kind : GroupSignal)
    (before after : Settlement.ResourceState) (returned : Unit) (held : Fd) (lease : Nat)
    (live : LiveLease before.kernel held lease)
    (execution : (io .server).execute (signalOnePidfdGroup description group descriptor kind) before returned after) :
    LiveLease after.kernel held lease := by
  obtain ⟨middle, sent, signal, rest⟩ := (io .server).bind_inv execution
  have kept := signal_io_preserves_existing_lease (io .server) transport.names Settlement.ResourceState.kernel
    transport.pidfd transport.frames descriptor held lease kind before middle sent live signal
  cases sent with
  | ok value => cases value; cases ((io .server).pure_inv rest).2; exact kept
  | error error =>
    dsimp only at rest
    split at rest
    · exact diagnostic_retains io client transport _ error middle after returned held lease kept rest
    · cases ((io .server).pure_inv rest).2; exact kept

private theorem body_retains
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (state : SupervisorState) (kind : GroupSignal) (entry : BoundProcessGroup)
    (member : entry ∈ state.registrations.confirmed) (seed : PUnit)
    (before after : Settlement.ResourceState) (returned : ForInStep PUnit)
    (execution : (io .server).execute (body state kind entry member seed) before returned after) :
    RetainsExcept [] before.kernel after.kernel := by
  intro held lease allowed live
  obtain ⟨middle, sent, signal, rest⟩ := (io .server).bind_inv execution
  have kept := RegistryLease.signal_io_retains_leases (io .server) transport.names Settlement.ResourceState.kernel
    transport.pidfd transport.frames state.registrations entry.token
    (match (generalizing := false) kind with | .term => .term | .kill => .kill) before middle sent signal held lease (by simp) live
  cases resultEq : sent.val with
  | ok value =>
    cases value
    simp only [resultEq] at rest
    obtain ⟨doneAt, ignored, first, final⟩ := (io .server).bind_inv rest
    cases ((io .server).pure_inv first).2
    cases ((io .server).pure_inv final).2
    exact kept
  | error error =>
    simp only [resultEq] at rest
    obtain ⟨doneAt, ignored, reported, final⟩ := (io .server).bind_inv rest
    cases ((io .server).pure_inv final).2
    exact diagnostic_retains io client transport _ error middle after ignored held lease kept reported

/-- A completed TERM or KILL sweep preserves every retained pidfd, including
when individual signals fail and the supervisor writes diagnostics. -/
theorem targets_retain_existing_leases
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (state : SupervisorState) (kind : GroupSignal) (before after : Settlement.ResourceState)
    (returned : Unit) (execution : (io .server).execute (targets state kind) before returned after) :
    RetainsExcept [] before.kernel after.kernel := by
  rw [targets, source_is_signal_targets] at execution
  obtain ⟨middle, ignored, daemon, rest⟩ := (io .server).bind_inv execution
  obtain ⟨doneAt, finished, registered, final⟩ := (io .server).bind_inv rest
  cases ((io .server).pure_inv final).2
  have retained := ArrayEntrySource.returned_bodies_preserve (io .server) state.registrations.confirmed (body state kind)
    (fun first last => RetainsExcept [] first.kernel last.kernel)
    (fun _ _ _ _ live => live)
    (fun _ _ _ first last held lease allowed live => last held lease allowed (first held lease allowed live))
    (body_retains io client transport state kind) () middle after finished registered
  intro held lease allowed live
  exact retained held lease allowed (one_retains io client transport "daemon group" state.registrations.daemonPgid
    state.daemonGroupHandle kind before middle ignored held lease live daemon)

/-- Native stderr operations cannot invoke pidfd signaling. Catch entry follows
the original action or the handler of an actual failed action. -/
structure DiagnosticEntries
    (io : MonadSemantics IO Settlement.ResourceState)
    (partialIO : PrefixSemantics IO io)
    (errors : ExceptionBoundary IO io)
    (native : SourceEntry.Boundary io partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (stderr : IO.FS.Stream) : Prop where
  stderrGet : ∀ {descriptor number flags before calledAt},
    ¬ native.calls IO.getStderr (.send descriptor number flags) before calledAt
  stderrWrite : ∀ {text descriptor number flags before calledAt},
    ¬ native.calls (stderr.putStr text) (.send descriptor number flags) before calledAt
  catching : ∀ {α : Type} {action : IO α} {handler : IO.Error → IO α}
      {descriptor number flags before calledAt},
    native.calls (tryCatch action handler) (.send descriptor number flags) before calledAt →
      native.calls action (.send descriptor number flags) before calledAt ∨
        ∃ failedAt error, errors.fails action before error failedAt ∧
          native.calls (handler error) (.send descriptor number flags) failedAt calledAt

private theorem diagnostic_has_no_signal
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (partialIO : PrefixSemantics IO (io .server))
    (native : SourceEntry.Boundary (io .server) partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (diagnostics : DiagnosticEntries (io .server) partialIO transport.errors native transport.stderr)
    (message : String) (error : Errno) (descriptor : Fd) (number : Int32) (flags : UInt32)
    (before calledAt : Settlement.ResourceState) :
    ¬ native.calls (reportErrno message error) (.send descriptor number flags) before calledAt := by
  intro called
  rcases diagnostics.catching called with original | ⟨failedAt, caught, failed, handled⟩
  · unfold IO.eprintln IO.eprint at original
    rcases native.bind_inv original with getting | ⟨streamAt, stream, obtained, writing⟩
    · exact diagnostics.stderrGet getting
    · obtain ⟨rfl, _⟩ := transport.ambient.stderrRead obtained
      exact diagnostics.stderrWrite writing
  · exact native.pure_inv handled

private theorem one_signal_entry
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (partialIO : PrefixSemantics IO (io .server))
    (native : SourceEntry.Boundary (io .server) partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (diagnostics : DiagnosticEntries (io .server) partialIO transport.errors native transport.stderr)
    (description : String) (group : Pgid) (held descriptor : Fd) (kind : GroupSignal)
    (number : Int32) (flags : UInt32) (before calledAt : Settlement.ResourceState)
    (called : native.calls (signalOnePidfdGroup description group held kind)
      (.send descriptor number flags) before calledAt) :
    descriptor = held ∧ number = PidfdEffects.signalNumber kind ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  rcases native.bind_inv called with signal | ⟨middle, result, sent, continued⟩
  · exact GroupSignalSource.pidfd_signal_entry (io .server) partialIO native held descriptor kind
      number flags before calledAt signal
  · cases result with
    | ok value => exact False.elim (native.pure_inv continued)
    | error error =>
      dsimp only at continued
      split at continued
      · exact False.elim (diagnostic_has_no_signal io client transport partialIO native diagnostics
          _ error descriptor number flags middle calledAt continued)
      · exact False.elim (native.pure_inv continued)

private theorem body_signal_entry
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (partialIO : PrefixSemantics IO (io .server))
    (native : SourceEntry.Boundary (io .server) partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (diagnostics : DiagnosticEntries (io .server) partialIO transport.errors native transport.stderr)
    (state : SupervisorState) (kind : GroupSignal) (selected : BoundProcessGroup)
    (member : selected ∈ state.registrations.confirmed) (seed : PUnit)
    (descriptor : Fd) (number : Int32) (flags : UInt32) (before calledAt : Settlement.ResourceState)
    (called : native.calls (body state kind selected member seed)
      (.send descriptor number flags) before calledAt) :
    ∃ entry, state.registrations.findToken? selected.token = some entry ∧ entry.phase = .confirmed ∧
      descriptor = entry.leaderHandle ∧ number = PidfdEffects.signalNumber kind ∧
      flags = Constants.pidfdSignalProcessGroup ∧ calledAt = before := by
  rcases native.bind_inv called with signal | ⟨middle, result, sent, continued⟩
  · have found := GroupSignalSource.signal_entry_is_confirmed (io .server) partialIO native
      state.registrations selected.token (match (generalizing := false) kind with | .term => .term | .kill => .kill)
      descriptor number flags before calledAt signal
    cases kind <;> exact found
  · cases resultEq : result.val with
    | ok value =>
      cases value
      simp only [resultEq] at continued
      rcases native.bind_inv continued with reporting | ⟨doneAt, ignored, completed, final⟩
      · exact False.elim (native.pure_inv reporting)
      · exact False.elim (native.pure_inv final)
    | error error =>
      simp only [resultEq] at continued
      rcases native.bind_inv continued with reporting | ⟨doneAt, ignored, completed, final⟩
      · exact False.elim (diagnostic_has_no_signal io client transport partialIO native diagnostics
          _ error descriptor number flags middle calledAt reporting)
      · exact False.elim (native.pure_inv final)

/-- Every pidfd signal entered during the actual shutdown sweep targets either
the daemon descriptor or a confirmed registration's retained original lease. -/
theorem targets_signal_uses_confirmed_lease
    (io : SessionDuplex.Side → MonadSemantics IO Settlement.ResourceState)
    (client : Guard.Client.Client) (transport : CustodyTransport.Transport io client)
    (partialIO : PrefixSemantics IO (io .server))
    (native : SourceEntry.Boundary (io .server) partialIO PidfdEffects.Operation PidfdEffects.invoke)
    (diagnostics : DiagnosticEntries (io .server) partialIO transport.errors native transport.stderr)
    (state : SupervisorState) (kind : GroupSignal)
    (before calledAt : Settlement.ResourceState)
    (owned : InventoryOwnership state.registrations before.kernel)
    (descriptor : Fd) (number : Int32) (flags : UInt32)
    (called : native.calls (targets state kind) (.send descriptor number flags) before calledAt) :
    number = PidfdEffects.signalNumber kind ∧ flags = Constants.pidfdSignalProcessGroup ∧
      ((descriptor = state.daemonGroupHandle ∧ calledAt = before) ∨
        ∃ token entry lease, state.registrations.findToken? token = some entry ∧ entry.phase = .confirmed ∧
          descriptor = entry.leaderHandle ∧ LiveLease before.kernel descriptor lease ∧
            LiveLease calledAt.kernel descriptor lease) := by
  rw [targets, source_is_signal_targets] at called
  rcases native.bind_inv called with daemon | ⟨middle, ignored, daemon, remaining⟩
  · obtain ⟨same, signal, group, unchanged⟩ := one_signal_entry io client transport partialIO native diagnostics
      "daemon group" state.registrations.daemonPgid state.daemonGroupHandle descriptor kind number flags before calledAt daemon
    exact ⟨signal, group, Or.inl ⟨same, unchanged⟩⟩
  · rcases native.bind_inv remaining with registered | ⟨doneAt, finished, loop, final⟩
    · obtain ⟨selected, member, seed, enteredAt, retained, entered⟩ := ArrayEntrySource.entry_has_body
        (io .server) partialIO PidfdEffects.invoke native state.registrations.confirmed (body state kind)
        (fun first last => RetainsExcept [] first.kernel last.kernel)
        (fun _ _ _ _ live => live)
        (fun _ _ _ first last held lease allowed live => last held lease allowed (first held lease allowed live))
        (body_retains io client transport state kind) () (.send descriptor number flags) middle calledAt registered
      obtain ⟨entry, found, confirmed, same, signal, group, atEntry⟩ := body_signal_entry
        io client transport partialIO native diagnostics state kind selected member seed descriptor number flags enteredAt calledAt entered
      have member : entry ∈ state.registrations.ownedGroups.registry.values := List.mem_of_find?_eq_some found
      obtain ⟨lease, live⟩ := owned.live entry member
      rw [← same] at live
      have kept := retained descriptor lease (by simp) (one_retains io client transport "daemon group"
        state.registrations.daemonPgid state.daemonGroupHandle kind before middle ignored descriptor lease live daemon)
      exact ⟨signal, group, Or.inr ⟨selected.token, entry, lease, found, confirmed, same, live, atEntry ▸ kept⟩⟩
    · exact False.elim (native.pure_inv final)

end Process.ShutdownSignalSource

end
