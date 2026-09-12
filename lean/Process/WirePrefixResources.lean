module

public import Process.MemoryResources
public import Process.ChannelEpoch
import all Process.MemoryResources
import all Process.Guard.Client
import all Process.Effect
import all ProcessGuard.Posix

public section

namespace Process.WirePrefixResources

open Process.Effect Process.Settlement Process.MemoryResources ProcessGuard ProcessGuard.Posix
open Process.Guard.Client Process.Guard.Client.Client

structure NativeFrames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) : Prop where
  read : ∀ descriptor maximumBytes, partialIO.Frames (ResourceAdvance owned) (Native.readRaw descriptor maximumBytes)
  write : ∀ descriptor bytes offset count, partialIO.Frames (ResourceAdvance owned) (Native.writeRaw descriptor bytes offset count)
  close : ∀ descriptor, descriptor ∉ owned → partialIO.Frames (ResourceAdvance owned) (Native.closeRaw descriptor)
  throwing : ∀ {value : Type} (error : IO.Error), partialIO.Frames (ResourceAdvance owned) (throw error : IO value)

theorem close_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : NativeFrames io partialIO owned) (descriptor : Fd) (separate : descriptor ∉ owned) :
    partialIO.Frames (ResourceAdvance owned) (Posix.close descriptor) := by
  unfold Posix.close
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  · exact native.close descriptor separate

theorem read_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : NativeFrames io partialIO owned) (descriptor : Fd) (maximumBytes : UInt32) :
    partialIO.Frames (ResourceAdvance owned) (Posix.read descriptor maximumBytes) := by
  unfold Posix.read
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  · exact native.read descriptor maximumBytes

theorem write_all_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (owned : List Fd)
    (native : NativeFrames io partialIO owned) (descriptor : Fd) (bytes : ByteArray) :
    partialIO.Frames (ResourceAdvance owned) (writeAll descriptor bytes) := by
  unfold writeAll
  split
  · exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _
  · refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_
      (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)
    apply Machine.interpret_frames io partialIO runtime _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
    intro offset
    dsimp only [WriteEffects.machine, WriteEffects.step]
    split
    · trivial
    · refine ⟨native.write _ _ _ _, ?_⟩
      intro result
      cases result <;> dsimp only <;> split <;> try trivial
      split <;> trivial

theorem reply_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (owned : List Fd)
    (native : NativeFrames io partialIO owned) (descriptor : Fd) :
    partialIO.Frames (ResourceAdvance owned) (ReplyEffects.checked descriptor) := by
  apply Machine.interpret_frames io partialIO runtime _ (ResourceAdvance.refl owned) (ResourceAdvance.trans owned)
  intro accumulator
  refine ⟨read_prefix_frame io partialIO owned native descriptor 1, ?_⟩
  intro result
  cases result with
  | error error => dsimp only; split <;> trivial
  | ok bytes =>
    dsimp only
    split
    · trivial
    · split
      · trivial
      · split <;> trivial

private theorem fail_program_frames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (owned : List Fd) (native : NativeFrames io partialIO owned)
    (memory : PrefixControl io partialIO ProtocolState owned)
    (descriptor : Fd) (separate : descriptor ∉ owned) (state : ProtocolState) (error : Error) :
    (RequestEffects.fail descriptor state error).All (fun operation =>
      memory.prefixMemory.atomic.Frames (WorldAdvance owned) (RequestEffects.invoke operation)) :=
  ⟨memory.set_frame _, fun _ =>
    ⟨memory.lift_frame _ (close_prefix_frame io partialIO owned native descriptor separate), fun _ => trivial⟩⟩

private theorem request_program_frames (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (owned : List Fd)
    (native : NativeFrames io partialIO owned) (memory : PrefixControl io partialIO ProtocolState owned)
    (descriptor : Fd) (separate : descriptor ∉ owned) (state : ProtocolState) (request : Request) :
    (RequestEffects.program descriptor state request).All (fun operation =>
      memory.prefixMemory.atomic.Frames (WorldAdvance owned) (RequestEffects.invoke operation)) := by
  unfold RequestEffects.program
  split
  · trivial
  · unfold RequestEffects.transaction
    split
    · trivial
    · refine ⟨memory.set_frame _, ?_⟩
      intro value
      cases value
      refine ⟨memory.lift_frame _ (write_all_prefix_frame io partialIO runtime owned native descriptor _), ?_⟩
      intro written
      cases written with
      | error error => exact fail_program_frames io partialIO owned native memory descriptor separate _ _
      | ok value =>
        cases value
        refine ⟨memory.lift_frame _ (reply_prefix_frame io partialIO runtime owned native descriptor), ?_⟩
        intro received
        rcases received with ⟨result, certificate⟩
        cases result with
        | error error => exact fail_program_frames io partialIO owned native memory descriptor separate _ _
        | ok reply =>
          dsimp only
          split
          · exact ⟨memory.set_frame _, fun _ => trivial⟩
          · exact ⟨memory.set_frame _, fun _ => trivial⟩
          · exact fail_program_frames io partialIO owned native memory descriptor separate _ _

private theorem request_body_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO) (owned : List Fd)
    (native : NativeFrames io partialIO owned) (memory : PrefixControl io partialIO ProtocolState owned)
    (client : Client) (separate : client.descriptor ∉ owned) (request : Request) :
    memory.prefixMemory.atomic.Frames (WorldAdvance owned) (requestBody client request) := by
  refine memory.bind_frame _ _ memory.get_frame ?_
  intro current
  refine memory.bind_frame _ _ ?_ (fun _ => memory.pure_frame _)
  exact Program.interpret_frames memory.memory.atomic memory.prefixMemory.atomic (WorldAdvance owned)
    (fun _ => ResourceAdvance.refl owned _) (fun _ _ _ first rest => first.trans owned _ _ _ rest)
    _ _ (request_program_frames io partialIO runtime owned native memory client.descriptor separate current request)

theorem request_checked_prefix_frame (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.PrefixLoopBoundary io partialIO)
    (exceptions : ExceptionBoundary IO io) (catching : PrefixCatchBoundary IO io partialIO exceptions)
    (owned : List Fd) (native : NativeFrames io partialIO owned)
    (memory : PrefixControl io partialIO ProtocolState owned)
    (client : Client) (separate : client.descriptor ∉ owned) (request : Request) :
    partialIO.Frames (ResourceAdvance owned) (client.requestChecked request) := by
  apply PrefixSemantics.Frames.catching partialIO exceptions catching _ (ResourceAdvance.trans owned)
  · exact memory.lock_frame _ _ (request_body_prefix_frame io partialIO runtime owned native memory client separate request)
  · intro error
    refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ ?_
      (fun _ => native.throwing error)
    apply memory.lock_frame
    refine memory.bind_frame _ _ memory.get_frame ?_
    intro state
    refine memory.bind_frame _ _ (memory.set_frame _) ?_
    intro ignored
    exact memory.bind_frame _ _
      (memory.lift_frame _ (close_prefix_frame io partialIO owned native client.descriptor separate))
      (fun _ => memory.pure_frame _)

structure Control (io : MonadSemantics IO ResourceState) (partialIO : PrefixSemantics IO io) (owned : List Fd) where
  runtime : Machine.PrefixLoopBoundary io partialIO
  exceptions : ExceptionBoundary IO io
  catching : PrefixCatchBoundary IO io partialIO exceptions
  native : NativeFrames io partialIO owned
  memory : PrefixControl io partialIO ProtocolState owned

theorem Control.request_checked (control : Control io partialIO owned)
    (client : Client) (separate : client.descriptor ∉ owned) (request : Request) :
    partialIO.Frames (ResourceAdvance owned) (client.requestChecked request) :=
  request_checked_prefix_frame io partialIO control.runtime control.exceptions control.catching owned control.native control.memory
    client separate request

theorem Control.request (control : Control io partialIO owned)
    (client : Client) (separate : client.descriptor ∉ owned) (request : Request) :
    partialIO.Frames (ResourceAdvance owned) (client.request request) :=
  PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ (control.request_checked client separate request)
    (fun _ => PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _)

theorem Control.signal (control : Control io partialIO owned)
    (client : Client) (separate : client.descriptor ∉ owned) (token : RegistrationToken) (signal : ManagedSignal) :
    partialIO.Frames (ResourceAdvance owned) (client.signal token signal) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ (control.request client separate _) ?_
  intro result
  split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

theorem Control.release_checked (control : Control io partialIO owned)
    (client : Client) (separate : client.descriptor ∉ owned) (token : RegistrationToken) :
    partialIO.Frames (ResourceAdvance owned) (client.releaseChecked token) := by
  refine PrefixSemantics.Frames.bind partialIO _ (ResourceAdvance.trans owned) _ _ (control.request_checked client separate _) ?_
  intro result
  split <;> exact PrefixSemantics.Frames.pure partialIO _ (ResourceAdvance.refl owned) _

theorem Control.close (control : Control io partialIO owned)
    (client : Client) (separate : client.descriptor ∉ owned) :
    partialIO.Frames (ResourceAdvance owned) client.close := by
  apply control.memory.lock_frame
  refine control.memory.bind_frame _ _ control.memory.get_frame ?_
  intro state
  split
  · exact control.memory.pure_frame _
  · refine control.memory.bind_frame _ _ (control.memory.set_frame _) ?_
    intro ignored
    refine control.memory.bind_frame _ _
      (control.memory.lift_frame _ (close_prefix_frame io partialIO owned control.native client.descriptor separate)) ?_
    intro closed
    cases closed <;> exact control.memory.pure_frame _

end Process.WirePrefixResources
