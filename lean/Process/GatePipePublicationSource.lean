module

public import Process.GatePipeOriginalSource
import all Process.Managed

public section

namespace Process.GatePipePublicationSource

open Process.Effect Process.Managed Process.GatePipeSource Process.Guard.Registration

theorem published_handle_has_native_gate_write (io : MonadSemantics IO world)
    (catching : CatchBoundary IO io) (memory : Memory.Boundary Model.GuardedGroup.State world io)
    (ordered : world → world → Prop) (timeline : Timeline io ordered)
    (leave : ∀ mutex before after, memory.leave mutex before after → ordered before after)
    (owner : LaunchCleanupOwner) (launcher : Launcher) (child : IO.Process.Child PipedConfig)
    (name : String) (stdout : PumpEffects.Worker .stdout) (stderr : PumpEffects.Worker .stderr)
    (before after : world) (handle : Handle)
    (executed : owner.CompletesPostSpawn io launcher child name stdout stderr before handle after) :
    ∃ first last, io.execute (child.stdin.write (ByteArray.empty.push ProcessGuard.childHostGateByte)) first () last ∧
      ordered last after := by
  obtain ⟨spec, execution⟩ := executed
  obtain ⟨advancedAt, advanced, advancedRan, continued⟩ := io.bind_inv execution
  cases advanced with
  | error error =>
    obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
    cases (io.pure_inv impossible).1
  | ok advanced =>
    cases advanced
    obtain ⟨startupAt, startup, awaited, continued⟩ := io.bind_inv continued
    cases startup with
    | error error =>
      obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
      cases (io.pure_inv impossible).1
    | ok ready =>
      obtain ⟨matchedAt, matched, matchedRan, continued⟩ := io.bind_inv continued
      cases matched with
      | error error =>
        obtain ⟨_, _, _, impossible⟩ := io.bind_inv continued
        cases (io.pure_inv impossible).1
      | ok matched =>
        cases matched
        dsimp only at continued
        split at continued
        · obtain ⟨gatedAt, gated, gateRan, continued⟩ := io.bind_inv continued
          split at continued
          · cases (io.pure_inv continued).1
          · rename_i registration released
            obtain ⟨allocatedAt, operation, allocated, returned⟩ := io.bind_inv continued
            obtain ⟨first, last, write, prior⟩ := GatePipeOriginalSource.completed_gate_has_native_write
              io catching memory ordered timeline leave _ child owner _ name ready _ matchedAt gatedAt
              registration ⟨gated, gateRan, released⟩
            exact ⟨first, last, write, timeline.trans prior
              (timeline.trans (timeline.returned allocated) (timeline.returned returned))⟩
        · cases (io.pure_inv continued).1

end Process.GatePipePublicationSource
