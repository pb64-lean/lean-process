import ProcessGuard.Options
import ProcessGuard.Protocol
import ProcessGuard.Registry
import ProcessGuard.SupervisorInvariants
import Lean.Elab.Tactic.Decide

/-!
Compile-time propositions for the pure process-guard model.

These are declarations checked while this module is compiled, not an
imperative test harness. General invariants belong beside their definitions;
for example, `ProcessGuard.parseBoundedNat_sound` proves the range property for
every successful parse. This module pins protocol examples and bounded
state-machine behavior that are most naturally expressed as closed
propositions.
-/

namespace ProcessGuard.Test

open ProcessGuard

theorem decimal_accepts_leading_ascii_space_and_plus :
    parseBoundedNat "\t +17" 1 100 = some 17 := by
  native_decide

theorem decimal_accepts_negative_zero :
    parseBoundedNat "-0" 0 100 = some 0 := by
  native_decide

theorem decimal_rejects_trailing_space :
    parseBoundedNat "17 " 1 100 = none := by
  native_decide

theorem decimal_rejects_sign_without_digits :
    parseBoundedNat "+" 0 100 = none := by
  native_decide

theorem decimal_enforces_both_bounds :
    parseBoundedNat "101" 1 100 = none ∧
    parseBoundedNat "0" 1 100 = none := by
  native_decide

theorem repeated_supervisor_options_use_the_last_value :
    (match parseInvocation [
      "--control-fd", "3",
      "--control-fd", " +7",
      "--credential-directory", "/private/credentials",
      "--", "daemon", "arg"
    ] with
    | .ok (.supervisor options) =>
        options.controlFd == 7 &&
        options.bootstrapFd == defaultBootstrapFd &&
        options.command.toArray == #["daemon", "arg"]
    | _ => false) = true := by
  native_decide

theorem retirement_paths_are_a_pair :
    (match parseInvocation [
      "--credential-directory", "/credentials",
      "--retire-request", "/retire",
      "--", "daemon"
    ] with
    | .error _ => true
    | .ok _ => false) = true := by
  native_decide

theorem bootstrap_name_is_caller_selected :
    (match parseInvocation [
      "--bootstrap-name", "config.bin", "--credential-directory", "/credentials",
      "--", "worker"
    ] with
    | .ok (.supervisor options) => options.bootstrapName == "config.bin"
    | _ => false) = true := by
  native_decide

theorem bootstrap_name_rejects_unsafe_components :
    ["", ".", "..", "../escape", "/absolute", "a/b",
      String.singleton (Char.ofNat 0), String.ofList (List.replicate 256 'x')].all
      (fun name => !validBootstrapFileName name) = true := by
  native_decide

theorem protocol_parses_the_managed_signal_shape :
    (match parseRequest "SIGNAL 42 TERM" with
    | .ok (.signal processGroup .term) => processGroup.toNat == 42
    | _ => false) = true := by
  native_decide

theorem protocol_requires_canonical_opaque_tokens :
    (match parseRequest "CONFIRM +7" with
    | .error _ => true | .ok _ => false) = true := by
  native_decide

theorem protocol_rejects_token_spacing :
    (match parseRequest "ABORT  7" with
    | .error _ => true | .ok _ => false) = true := by
  native_decide

theorem protocol_rejects_leading_zero_token :
    (match parseRequest "RELEASE 07" with
    | .error _ => true | .ok _ => false) = true := by
  native_decide

theorem protocol_accepts_canonical_opaque_token :
    (match parseRequest "SIGNAL 7 TERM" with
    | .ok (.signal token .term) => token.toNat == 7
    | _ => false) = true := by
  native_decide

theorem protocol_rejects_ambiguous_spacing_and_reserved_groups :
    (match parseRequest "SIGNAL  42 TERM" with
    | .error _ => true
    | .ok _ => false) = true ∧
    (match parseRequest "ALIVE 1" with
    | .error _ => true
    | .ok _ => false) = true := by
  native_decide

theorem framing_retains_complete_prefixes_and_the_final_fragment :
    (let first := ({} : Framer).feed "PI".toUTF8
     let second := first.framer.feed "NG\r\nALIVE 2\nREG".toUTF8
     first.frames.isEmpty ∧
     first.error.isNone ∧
     second.frames.size = 2 ∧
     String.fromUTF8? second.frames[0]! = some "PING" ∧
     String.fromUTF8? second.frames[1]! = some "ALIVE 2" ∧
     second.framer.pendingSize = 3 ∧
     second.error.isNone) := by
  native_decide

theorem framing_enforces_the_fixed_buffer_bound :
    (let payload := ByteArray.mk (Array.replicate (controlBufferSize - 1) 65)
     let maximum := ({} : Framer).feed payload
     let overflow := maximum.framer.feed (ByteArray.mk #[65])
     let terminated := maximum.framer.feed (ByteArray.mk #[10])
     maximum.error.isNone ∧
     overflow.error = some .frameTooLarge ∧
     terminated.frames.size = 1 ∧
     terminated.error.isNone) := by
  native_decide

theorem framing_preserves_completed_frames_before_a_fatal_byte :
    (let result := ({} : Framer).feed
      ("PING\nALIVE 2\n".toUTF8 ++ ByteArray.mk #[0, 10])
     result.frames.size = 2 ∧
     String.fromUTF8? result.frames[0]! = some "PING" ∧
     String.fromUTF8? result.frames[1]! = some "ALIVE 2" ∧
     result.error = some .embeddedNul) := by
  native_decide

theorem framing_preserves_completed_frames_before_an_oversized_tail :
    (let oversized := ByteArray.mk (Array.replicate controlBufferSize 65)
     let result := ({} : Framer).feed ("PING\n".toUTF8 ++ oversized)
     result.frames.size = 1 ∧
     String.fromUTF8? result.frames[0]! = some "PING" ∧
     result.error = some .frameTooLarge) := by
  native_decide

theorem heartbeat_rejects_renewal_before_startup :
    (match (HeartbeatWindow.configured 25).renew 100 with
    | .error (.illegalTransition .unstarted .renewed) => true
    | _ => false) = true := by
  native_decide

theorem heartbeat_accepts_only_the_production_phase_sequence :
    (match (HeartbeatWindow.configured 25).beginStartup 100 50 with
    | .error _ => false
    | .ok startup =>
        startup.phase == .startup &&
        startup.deadlineMs == 150 &&
        (match startup.beginStartup 101 50 with
        | .error (.illegalTransition .startup .startup) =>
            match startup.renew 120 with
            | .error _ => false
            | .ok renewed =>
                renewed.phase == .renewed &&
                renewed.timeoutMs == 25 &&
                renewed.deadlineMs == 145 &&
                (match renewed.renew 130 with
                | .ok again =>
                    again.phase == .renewed && again.deadlineMs == 155
                | .error _ => false)
        | _ => false)) = true := by
  native_decide

theorem heartbeat_rejects_wrapping_startup_and_renewed_deadlines :
    (let maximum := UInt64.ofNat (2 ^ 64 - 1)
     let startupOverflow :=
       (HeartbeatWindow.configured 1).beginStartup maximum 1
     let renewalOverflow : Except HeartbeatError HeartbeatWindow :=
       match (HeartbeatWindow.configured 1).beginStartup 0 1 with
       | .error error => .error error
       | .ok startup => startup.renew maximum
     (match startupOverflow with
      | .error .deadlineOverflow => true
      | _ => false) &&
     (match renewalOverflow with
      | .error .deadlineOverflow => true
      | _ => false)) = true := by
  native_decide

theorem heartbeat_accepts_the_exact_uint64_deadline_boundary :
    (let maximum := UInt64.ofNat (2 ^ 64 - 1)
     match (HeartbeatWindow.configured 0).beginStartup maximum 0 with
     | .ok startup => startup.deadlineMs == maximum
     | .error _ => false) = true := by
  native_decide

theorem registration_inventory_initializes_frontier_and_daemon_identity :
    (let inventory := RegistrationInventory.empty 101 202
     inventory.nextRegistrationToken == 1 &&
     inventory.size == 0 &&
     inventory.daemonPgid == 202 &&
     (match inventory.nextToken? with
      | some token => token.toNat == 1
      | none => false)) = true := by
  native_decide

theorem registration_inventory_registers_exact_frontier_and_increments :
    (match ProcessGroupId.ofNat? 303 with
    | none => false
    | some processGroup =>
        let inventory := RegistrationInventory.empty 101 202
        match inventory.register processGroup 77 with
        | .error _ => false
        | .ok (token, next) =>
            token.toNat == 1 &&
            next.nextRegistrationToken == 2 &&
            next.containsToken token &&
            next.daemonPgid == 202) = true := by
  native_decide

theorem registration_inventory_confirm_remove_preserve_frontier :
    (match ProcessGroupId.ofNat? 303 with
    | none => false
    | some processGroup =>
        let inventory := RegistrationInventory.empty 101 202
        match inventory.register processGroup 77 with
        | .error _ => false
        | .ok (token, registered) =>
            match registered.confirm token with
            | .error _ => false
            | .ok confirmed =>
                match confirmed.findToken? token with
                | none => false
                | some confirmedEntry =>
                    confirmedEntry.phase == .confirmed &&
                    confirmed.nextRegistrationToken == 2 &&
                    (match confirmed.remove token with
                    | .error _ => false
                    | .ok (removed, empty) =>
                        removed == confirmedEntry &&
                        empty.size == 0 &&
                        empty.nextRegistrationToken == 2 &&
                        empty.daemonPgid == 202)) = true := by
  native_decide

theorem registration_inventory_rejects_exhausted_frontier
    (inventory : RegistrationInventory daemonPid)
    (processGroup : ProcessGroupId)
    (exhausted : intMax < inventory.nextRegistrationToken) :
    inventory.register processGroup 77 = .error .tokenExhausted :=
  inventory.register_fails_when_frontier_exhausted processGroup 77 exhausted

theorem registration_inventory_maximum_success_exhausts_next_token
    (inventory next : RegistrationInventory daemonPid)
    (processGroup : ProcessGroupId) (token : RegistrationToken)
    (atMaximum : inventory.nextRegistrationToken = intMax)
    (success : inventory.register processGroup 77 = .ok (token, next)) :
    next.nextRegistrationToken = intMax + 1 ∧ next.nextToken? = none :=
  inventory.maximum_registration_exhausts_frontier
    next processGroup 77 token atMaximum success

theorem registration_inventory_retained_token_cannot_equal_frontier
    (inventory : RegistrationInventory daemonPid)
    (entry : BoundProcessGroup)
    (member : entry ∈ inventory.ownedGroups.registry.values)
    (frontier : RegistrationToken)
    (created : inventory.nextToken? = some frontier) :
    entry.token ≠ frontier :=
  inventory.frontier_token_is_not_retained entry member frontier created

private def fillRegistry : Nat → Nat → GroupRegistry → Except RegistryError GroupRegistry
  | 0, _, registry => pure registry
  | count + 1, value, registry => do
      let processGroup ← match ProcessGroupId.ofNat? value with
        | some processGroup => pure processGroup
        | none => .error .full
      let token ← match RegistrationToken.ofNat? (value - 1) with
        | some token => pure token
        | none => .error .full
      let entry : BoundProcessGroup := {
        token, processGroup, leaderHandle := UInt32.ofNat value
      }
      fillRegistry count (value + 1) (← registry.add entry)

theorem registry_removal_returns_the_exact_bound_entry :
    (match ProcessGroupId.ofNat? 2,
        ProcessGroupId.ofNat? 3,
        ProcessGroupId.ofNat? 4,
        RegistrationToken.ofNat? 1,
        RegistrationToken.ofNat? 2,
        RegistrationToken.ofNat? 3 with
    | some first, some middle, some last,
        some firstToken, some middleToken, some lastToken =>
        let firstEntry : BoundProcessGroup := {
          token := firstToken, processGroup := first, leaderHandle := 12
        }
        let middleEntry : BoundProcessGroup := {
          token := middleToken, processGroup := middle, leaderHandle := 13
        }
        let lastEntry : BoundProcessGroup := {
          token := lastToken, processGroup := last, leaderHandle := 14
        }
        match ({} : GroupRegistry).add firstEntry with
        | .error _ => false
        | .ok one =>
            match one.add middleEntry with
            | .error _ => false
            | .ok two =>
                match two.add lastEntry with
                | .error _ => false
                | .ok three =>
                    match three.remove firstToken with
                    | .error _ => false
                    | .ok (removedEntry, removed) =>
                        removedEntry == firstEntry &&
                        removed.toArray == #[middleEntry, lastEntry]
    | _, _, _, _, _, _ => false) = true := by
  native_decide

private def fullRegistryRejectsDuplicateGroup : Bool :=
  match fillRegistry maxRegisteredGroups 2 {} with
  | .error _ => false
  | .ok full =>
      full.size == maxRegisteredGroups &&
      (match ProcessGroupId.ofNat? 2, RegistrationToken.ofNat? 5000 with
      | some existing, some freshToken =>
          let duplicate : BoundProcessGroup := {
            token := freshToken, processGroup := existing, leaderHandle := 99
          }
          match full.add duplicate with
          | .error .duplicate => true
          | _ => false
      | _, _ => false)

theorem registry_is_bounded_and_duplicate_groups_are_rejected :
    fullRegistryRejectsDuplicateGroup = true := by
  native_decide

end ProcessGuard.Test

def main : IO Unit := pure ()
