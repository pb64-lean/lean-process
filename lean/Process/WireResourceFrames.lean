module

public import Process.ChannelEpoch
public import Process.Settlement
import all Process.ChannelEpoch
import all Process.Guard.Client
import all ProcessGuard.Posix

public section

namespace Process.WireResourceFrames

open Process.Effect Process.Settlement ProcessGuard ProcessGuard.Posix
open Process.Guard.Client Process.Guard.Client.Client

structure Native (io : MonadSemantics IO ResourceState) : Prop where
  write : ∀ {α} {operation : WriteEffects.Operation α} {before after result},
    io.execute (WriteEffects.invoke operation) before result after → ResourceAdvance [] before after
  read : ∀ {α} {operation : ReplyEffects.Operation α} {before after result},
    io.execute (ReplyEffects.invoke operation) before result after → ResourceAdvance [] before after
  close : ∀ descriptor before result after,
    io.execute (Posix.close descriptor) before result after → ResourceAdvance [] before after

theorem observations_frame {Op : Type → Type}
    (before after : ResourceState) (trace : List (Event Op))
    (observed : Observes (fun before _ _ after => ResourceAdvance [] before after) before trace after) :
    ResourceAdvance [] before after := by
  induction observed with
  | nil => exact ResourceAdvance.refl [] _
  | cons step rest ih => exact step.trans [] _ _ _ ih

theorem write_all_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : Native io) (descriptor : Fd) (bytes : ByteArray) (before after : ResourceState)
    (result : SysResult Unit) (execution : io.execute (writeAll descriptor bytes) before result after) :
    ResourceAdvance [] before after := by
  unfold writeAll at execution
  split at execution
  · obtain ⟨_, unchanged⟩ := io.pure_inv execution
    exact unchanged ▸ ResourceAdvance.refl [] before
  · obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
    obtain ⟨_, unchanged⟩ := io.pure_inv returned
    cases unchanged
    obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io runtime
      (fun before _ _ after => ResourceAdvance [] before after)
      (WriteEffects.machine descriptor bytes) WriteEffects.invoke native.write
      0 before after checked ran
    exact observations_frame before after trace observed

theorem read_reply_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : Native io) (descriptor : Fd) (before after : ResourceState)
    (result : {value : Except Error Reply //
      ∃ trace, (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace value})
    (execution : io.execute (ReplyEffects.checked descriptor) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨trace, _, observed⟩ := Machine.interpret_refines io runtime
    (fun before _ _ after => ResourceAdvance [] before after)
    (ReplyEffects.machine descriptor) ReplyEffects.invoke native.read
    ResponseAccumulator.empty before after result execution
  exact observations_frame before after trace observed

theorem request_body_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : Native io) (memory : Memory.Boundary ProtocolState ResourceState io)
    (client : Client) (request : Request) (before after : ResourceState × ProtocolState)
    (result : CheckedRequest client request)
    (execution : client.ExecutesRequestBody request memory.atomic before result after) :
    ResourceAdvance [] before.1 after.1 := by
  obtain ⟨trace, followed, observed⟩ := ChannelEpoch.requestBody_has_native_history io memory client request
    before after result execution
  clear followed execution
  have framed : Observes (fun before _ _ after => ResourceAdvance [] before.1 after.1)
      before trace after := by
    induction observed with
    | nil => exact .nil
    | cons step rest ih =>
      refine Observes.cons ?_ ih
      rename_i first α operation returned middle tail last
      cases operation with
      | publish state =>
        change _ = (_, state) at step
        exact (congrArg Prod.fst step) ▸ ResourceAdvance.refl [] _
      | write descriptor bytes => exact write_all_frame io runtime native descriptor bytes _ _ _ step.2
      | read descriptor => exact read_reply_frame io runtime native descriptor _ _ _ step.2
      | close descriptor => exact native.close descriptor _ _ _ step.2
  exact observations_frame before.1 after.1 trace (Memory.observations_project _ framed)

theorem request_checked_frame (io : MonadSemantics IO ResourceState) (runtime : Machine.LoopBoundary io)
    (native : Native io) (catching : CatchBoundary IO io) (throwing : ChannelEpoch.ThrowBoundary io)
    (memory : Memory.Boundary ProtocolState ResourceState io) (frames : CellFrames io memory)
    (client : Client) (request : Request) (before after : ResourceState)
    (result : CheckedRequest client request)
    (execution : io.execute (client.requestChecked request) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨first, last, initial, final, locked, ran⟩ :=
    ChannelEpoch.requestChecked_has_locked_execution io catching throwing memory client request before after result execution
  have entryFrame := frames.enter _ _ _ locked.1
  have exitFrame := frames.leave _ _ _ locked.2.1
  have bodyFrame := request_body_frame io runtime native memory client request (first, initial) (last, final) result ran
  exact (entryFrame.trans [] _ _ _ bodyFrame).trans [] _ _ _ exitFrame

structure Control (io : MonadSemantics IO ResourceState) where
  runtime : Machine.LoopBoundary io
  native : Native io
  catching : CatchBoundary IO io
  throwing : ChannelEpoch.ThrowBoundary io
  memory : Memory.Boundary ProtocolState ResourceState io
  frames : CellFrames io memory

theorem Control.request_checked (io : MonadSemantics IO ResourceState) (control : Control io)
    (client : Client) (request : Request) (before after : ResourceState)
    (result : CheckedRequest client request)
    (execution : io.execute (client.requestChecked request) before result after) :
    ResourceAdvance [] before after :=
  request_checked_frame io control.runtime control.native control.catching control.throwing
    control.memory control.frames client request before after result execution

theorem Control.request (io : MonadSemantics IO ResourceState) (control : Control io)
    (client : Client) (request : Request) (before after : ResourceState) (result : Except Error Result)
    (execution : io.execute (client.request request) before result after) : ResourceAdvance [] before after := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  obtain ⟨_, unchanged⟩ := io.pure_inv returned
  cases unchanged
  exact control.request_checked io client request before after checked ran

theorem Control.release_checked (io : MonadSemantics IO ResourceState) (control : Control io)
    (client : Client) (token : RegistrationToken) (before after : ResourceState) (result : CheckedRelease token)
    (execution : io.execute (client.releaseChecked token) before result after) : ResourceAdvance [] before after := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  have unchanged : after = finishedAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  exact control.request_checked io client (.release token) before after checked ran

theorem Control.signal (io : MonadSemantics IO ResourceState) (control : Control io)
    (client : Client) (token : RegistrationToken) (signal : ManagedSignal)
    (before after : ResourceState) (result : Except Error Unit)
    (execution : io.execute (client.signal token signal) before result after) : ResourceAdvance [] before after := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  have unchanged : after = finishedAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  exact control.request io client (.signal token signal) before after checked ran

theorem Control.acknowledge (io : MonadSemantics IO ResourceState) (control : Control io)
    (client : Client) (request : Request) (unexpected : String)
    (before after : ResourceState) (result : Except Error (Acknowledged request))
    (execution : io.execute (client.acknowledgeChecked request unexpected) before result after) :
    ResourceAdvance [] before after := by
  obtain ⟨finishedAt, checked, ran, returned⟩ := io.bind_inv execution
  have unchanged : after = finishedAt := by
    split at returned <;> exact (io.pure_inv returned).2
  cases unchanged
  exact control.request_checked io client request before after checked ran

end Process.WireResourceFrames
