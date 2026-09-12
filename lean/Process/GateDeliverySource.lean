module

public import Process.GatePrefixSource
import all Process.Managed
import all Process.CustodyBorrowSource

public section

namespace Process.GateDeliverySource

open Process.Effect Process.Managed Process.Model.GuardedGroup Process.Guard.Registration

inductive Operation : Type → Type where
  | publish : Operation Unit
  | write : Operation Unit
  | flush : Operation Unit

def program : Program Operation Unit :=
  .call .publish fun () => .call .write fun () => .call .flush fun () => .done ()

def invoke (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner)
    (registration : Registration) : Operation α → IO α
  | .publish => owner.resources.target.atomically do
      set (ContainmentEffects.Target.guarded registration owner.resources.observeRootExit owner.resources.rootReaped)
  | .write => child.stdin.write (ByteArray.empty.push ProcessGuard.childHostGateByte)
  | .flush => child.stdin.flush

theorem delivery_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (child : IO.Process.Child PipedConfig) (owner : LaunchCleanupOwner) (registration : Registration)
    (before after : world)
    (progressed : GateEffects.DeliveryAction child owner registration fun action => partialIO.progress action before after) :
    Program.Prefix program io partialIO (invoke child owner registration) before after := by
  rcases partialIO.bind_inv progressed with publishing | ⟨publishedAt, published, publish, continued⟩
  · exact .invoking [] .publish before .here .nil publishing
  · cases published
    rcases partialIO.bind_inv continued with writing | ⟨writtenAt, written, write, continued⟩
    · exact .invoking [⟨Unit, .publish, ()⟩] .write publishedAt (.step .here) (.cons publish .nil) writing
    · cases written
      exact .invoking [⟨Unit, .publish, ()⟩, ⟨Unit, .write, ()⟩] .flush writtenAt
        (.step (.step .here)) (.cons publish (.cons write .nil)) continued

theorem write_has_published_target (trace : List (Event Operation))
    (invoked : Invokes program trace .write) : trace = [⟨Unit, .publish, ()⟩] := by
  cases invoked with
  | step remaining =>
    rename_i published
    cases published
    cases remaining with
    | here => rfl
    | step remaining => cases remaining with
      | step remaining => cases remaining

theorem flush_has_written_byte (trace : List (Event Operation))
    (invoked : Invokes program trace .flush) :
    trace = [⟨Unit, .publish, ()⟩, ⟨Unit, .write, ()⟩] := by
  cases invoked with
  | step remaining =>
    rename_i published
    cases published
    cases remaining with
    | step remaining =>
      rename_i written
      cases written
      cases remaining with
      | here => rfl
      | step remaining => cases remaining

def ProtectedPrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registration : Registration) (action : IO α) (before after : world) : Prop :=
  registration.CustodyCell fun mutex =>
    prefixMemory.acquiring mutex before after ∨
      ∃ (first last : world) (initial : State),
        memory.enter mutex before first ∧ memory.contents mutex first initial ∧
        Program.Prefix (CustodyBorrowSource.program registration) memory.atomic prefixMemory.atomic
          (CustodyBorrowSource.invoke action) (first, initial) (last, initial) ∧
        prefixMemory.departing mutex last after

theorem protected_gate_source_prefix (io : MonadSemantics IO world)
    (partialIO : PrefixSemantics IO io) (exceptions : ExceptionBoundary IO io)
    (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (memory : Memory.Boundary State world io)
    (prefixMemory : Memory.PrefixBoundary State world io memory partialIO)
    (registrar : Registrar) (child : IO.Process.Child PipedConfig)
    (owner : LaunchCleanupOwner) (name : String) (registration : Registration) (before after : world)
    (progressed : GateEffects.OperationProgresses io partialIO registrar child owner name
      (.writeGate registration) before after) :
    GateEffects.DeliveryAction child owner registration fun action =>
      ProtectedPrefix io partialIO memory prefixMemory registration action before after := by
  have borrowed := GatePrefixSource.write_operation_prefix io partialIO exceptions catching memory prefixMemory
    registrar child owner name registration before after progressed
  rcases borrowed with acquiring | ⟨first, last, initial, entered, contents, body, _, departing⟩
  · exact .inl acquiring
  · exact .inr ⟨first, last, initial, entered, contents,
      CustodyBorrowSource.body_source_prefix io partialIO memory prefixMemory registration _ _ _ body, departing⟩

end Process.GateDeliverySource
