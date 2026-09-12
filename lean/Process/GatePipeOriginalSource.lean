module

public import Process.GatePipeSource
public import Process.CompletionSource
import all Process.GatePipeSource
import all Process.CompletionSource
import all Process.Managed
import all Process.Guard.Registration

public section

namespace Process.GatePipeOriginalSource

open Process.Effect Process.Managed Process.GatePipeSource ProcessGuard.Posix Process.Guard.Registration

/-- Completed native stdin writes and mutex leaves have chronological event
positions in the same pipe history. -/
structure WriteEvents (parent childIO : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world parent)
    (child : IO.Process.Child PipedConfig) (ordered : world → world → Prop)
    (pipe : NativePipe parent childIO child ordered) (position : world → Nat) : Prop where
  write : ∀ bytes before after, parent.execute (child.stdin.write bytes) before () after →
    pipe.writes child.stdin bytes before ∧ position before < position after
  leave : ∀ mutex before after, memory.leave mutex before after → ordered before after
  monotone : ∀ before after, ordered before after → position before ≤ position after

private theorem borrowed_success_has_action (io : MonadSemantics IO world)
    (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (ordered : world → world → Prop)
    (leave : ∀ mutex before after, memory.leave mutex before after → ordered before after)
    (registration : Registration) (action : IO Unit) (before after : world)
    (executed : io.execute (registration.withConfirmedCustody action) before (.ok ()) after) :
    ∃ first last, io.execute action first () last ∧ ordered last after := by
  obtain ⟨acquired, released, initial, final, entered, left, contents, stored, ran⟩ := memory.lock_inv executed
  obtain ⟨readAt, state, read, continued⟩ := memory.atomic.bind_inv ran
  obtain ⟨same, unchanged⟩ := memory.get_inv read
  subst readAt state
  split at continued
  · cases (memory.atomic.pure_inv continued).1
  · cases (memory.atomic.pure_inv continued).1
  · obtain ⟨actedAt, result, acted, returned⟩ := memory.atomic.bind_inv continued
    cases result
    have unchanged := (memory.atomic.pure_inv returned).2
    have worldEq := congrArg Prod.fst unchanged
    have actionRan := (memory.lift_inv acted).2
    refine ⟨acquired, actedAt.1, actionRan, ?_⟩
    rw [← worldEq]
    exact leave _ _ _ left

private theorem write_gate_has_native_write (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (leave : ∀ mutex before after, memory.leave mutex before after → ordered before after)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (name : String)
    (registration : Registration) (before after : world)
    (executed : GateEffects.Invoked io registrar child owner name (.writeGate registration) before (.ok ()) after) :
    ∃ first last, io.execute (child.stdin.write (ByteArray.empty.push ProcessGuard.childHostGateByte)) first () last ∧
      ordered last after := by
  rcases catching.catch_inv executed with normal | ⟨failedAt, error, impossible⟩
  · obtain ⟨borrowedAt, returned, borrowed, continued⟩ := io.bind_inv normal
    cases returned with
    | error error => cases (io.pure_inv continued).1
    | ok value =>
      cases value
      have unchanged := (io.pure_inv continued).2
      subst after
      obtain ⟨first, last, delivered, left⟩ := borrowed_success_has_action io memory ordered leave registration _ before borrowedAt borrowed
      obtain ⟨publishedAt, published, publication, rest⟩ := io.bind_inv delivered
      cases published
      obtain ⟨writtenAt, written, write, flushed⟩ := io.bind_inv rest
      cases written
      exact ⟨publishedAt, writtenAt, write, timeline.trans (timeline.returned flushed) left⟩
  · cases (io.pure_inv impossible).1

theorem completed_gate_has_native_write (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (leave : ∀ mutex before after, memory.leave mutex before after → ordered before after)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (directory : Fd) (name : String) (ready : ReadyEffects.Accepted directory name child.pid)
    (group : ProcessGuard.ProcessGroupId) (before after : world) (registration : Registration)
    (executed : GateEffects.Runs io registrar child owner directory name ready group before registration after) :
    ∃ first last, io.execute (child.stdin.write (ByteArray.empty.push ProcessGuard.childHostGateByte)) first () last ∧
      ordered last after := by
  obtain ⟨checked, ran, success⟩ := executed
  obtain ⟨trace, followed, observed⟩ := Program.interpret_refines io
    (fun first operation result last => GateEffects.Invoked io registrar child owner name operation first result last)
    (GateEffects.invoke registrar child owner name) (fun ran => ran) _ before after checked ran
  rw [success] at followed
  obtain ⟨_, tentative, traceEq⟩ := CompletionSource.gate_program_success_trace directory name child.pid ready group trace registration followed
  rw [traceEq] at observed
  cases observed with | cons _ observed =>
    cases observed with | cons _ observed =>
      cases observed with | cons _ observed =>
        cases observed with | cons _ observed =>
          cases observed with | cons _ observed =>
            cases observed with | cons _ observed =>
              cases observed with | cons _ observed =>
                cases observed with | cons written remaining =>
                  obtain ⟨first, last, write, prior⟩ := write_gate_has_native_write io catching memory ordered timeline leave
                    registrar child owner name registration _ _ written
                  exact ⟨first, last, write, timeline.trans prior (GatePipeSource.observations_ordered io ordered timeline _ _ _ _ remaining)⟩

end Process.GatePipeOriginalSource
