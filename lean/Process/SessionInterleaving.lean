module

public import Process.SessionScript
import all Process.SessionScript
import all Process.SessionDuplex
import all ProcessGuard.Posix

public section

namespace Process.SessionInterleaving

open Process.Effect ProcessGuard ProcessGuard.Posix Process.SessionDuplex Process.SessionScript

/-- The non-channel leaves of the control receiver are individual native calls. -/
inductive AuxiliaryPrimitive : {α : Type} → IO α → Prop where
  | open (pid : Pid) : AuxiliaryPrimitive (Native.pidfdOpenRaw pid Constants.pidfdOpenFlags)
  | pollExit (descriptor : Fd) :
      AuxiliaryPrimitive (Native.pollRaw descriptor (Int32.ofNat Constants.pollIn.toNat) 0)
  | send (descriptor : Fd) (signal : Int32) (flags : UInt32) :
      AuxiliaryPrimitive (Native.pidfdSendSignalRaw descriptor signal flags)
  | close (descriptor : Fd) : AuxiliaryPrimitive (Native.closeRaw descriptor)
  | clock : AuxiliaryPrimitive IO.monoMsNow

def Only (side : Side) : Script α → Prop
  | .pure _ => True
  | .bind first next => Only side first ∧ ∀ result, Only side (next result)
  | .native operation => operation.side = side
  | .auxiliary operation => AuxiliaryPrimitive operation
  | .program _ invoke => ∀ {β} operation, Only side (invoke (β := β) operation)
  | .machine _ invoke _ => ∀ {β} operation, Only side (invoke (β := β) operation)

theorem read_only (side : Side) (descriptor : Fd) (maximum : UInt32) :
    Only side (readScript side descriptor maximum) := by
  unfold readScript
  split <;> trivial

theorem write_only (side : Side) (descriptor : Fd) (bytes : ByteArray) :
    Only side (writeScript side descriptor bytes) := by
  unfold writeScript
  split
  · trivial
  · constructor
    · intro α operation
      cases operation
      rfl
    · intro; trivial

theorem send_only (descriptor : Fd) (response : Response) : Only .server (sendScript descriptor response) := by
  intro α operation
  cases operation
  exact write_only .server _ _

theorem pidfd_only (side : Side) (operation : PidfdEffects.Operation α) : Only side (pidfdOperation operation) := by
  cases operation with
  | «open» pid => exact .open pid
  | pollExit descriptor => exact .pollExit descriptor
  | send descriptor signal flags => exact .send descriptor signal flags
  | close descriptor => exact .close descriptor

theorem close_only (side : Side) (descriptor : Fd) : Only side (closeScript descriptor) := by
  unfold closeScript
  split
  · trivial
  · exact .close descriptor

theorem admission_only (operation : AdmissionEffects.Operation α) : Only .server (admissionOperation operation) := by
  cases operation with
  | «open» group => exact ⟨fun operation => pidfd_only .server operation, fun _ => trivial⟩
  | close descriptor => exact close_only .server descriptor

theorem group_only (operation : GroupEffects.Operation α) : Only .server (groupOperation operation) := by
  cases operation with
  | signal entry signal => exact ⟨fun operation => pidfd_only .server operation, fun _ => trivial⟩
  | probe entry => exact ⟨fun operation => pidfd_only .server operation, fun _ => trivial⟩
  | close entry => exact close_only .server entry.leaderHandle

theorem custody_only (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
    Only .server (custodyScript descriptor inventory request) := by
  intro α operation
  cases operation with
  | register | abort => exact fun operation => admission_only operation
  | signal | release => exact fun operation => group_only operation
  | send descriptor response => exact send_only descriptor response

theorem clock_only : Only .server clockScript := by
  refine ⟨.clock, ?_⟩
  intro now
  dsimp only [clockScript]
  split <;> trivial

theorem control_only (descriptor : Fd) (state : ControlEffects.State daemonPid) (bytes : ByteArray) :
    Only .server (controlScript descriptor state bytes) := by
  intro α operation
  cases operation with
  | clock => exact clock_only
  | send descriptor response => exact send_only descriptor response
  | custody descriptor inventory request => exact custody_only descriptor inventory request

theorem frames_only (descriptor : Fd) (state : ControlEffects.State daemonPid) (frames : Array ByteArray) (index : Nat) :
    Only .server (framesScript descriptor state frames index) := by
  intro α operation
  cases operation
  apply control_only

theorem receive_only (descriptor : Fd) (state : ControlEffects.Receive.State daemonPid) :
    Only .server (receiveScript descriptor state) := by
  intro α operation
  cases operation with
  | read descriptor maximum => exact read_only .server descriptor maximum
  | frames descriptor state frames => exact frames_only descriptor state frames 0
  | send descriptor response => exact send_only descriptor response

theorem reply_only (descriptor : Fd) : Only .client (replyScript descriptor) := by
  intro α operation
  cases operation
  exact read_only .client _ _

theorem Only.reduce (side : Side) (before after : Script α) (step : Script.Reduce before after)
    (allowed : Only side before) : Only side after := by
  induction step with
  | bindPure value next => exact allowed.2 value
  | bindAction step ih => exact ⟨ih allowed.1, allowed.2⟩
  | programDone => trivial
  | programCall operation next invoke => exact ⟨allowed operation, fun _ => ⟨allowed, fun _ => trivial⟩⟩
  | machine source invoke initial =>
    refine ⟨allowed, ?_⟩
    intro returned
    unfold machineContinuation
    split
    · trivial
    · exact ⟨allowed, fun _ => trivial⟩

theorem Only.awaits (side : Side) (script : Script α) (operation : RawOperation β) (resume : β → Script α)
    (selected : Script.Awaits script operation resume) (allowed : Only side script) :
    operation.side = side ∧ ∀ result, Only side (resume result) := by
  induction selected with
  | native operation => exact ⟨allowed, fun _ => trivial⟩
  | bind selected ih =>
    obtain ⟨owner, next⟩ := ih allowed.1
    exact ⟨owner, fun result => ⟨next result, allowed.2⟩⟩

theorem Only.auxiliary (side : Side) (script : Script α) (operation : IO β) (resume : β → Script α)
    (selected : Script.Auxiliary script operation resume) (allowed : Only side script) :
    AuxiliaryPrimitive operation ∧ ∀ result, Only side (resume result) := by
  induction selected with
  | auxiliary operation => exact ⟨allowed, fun _ => trivial⟩
  | bind selected ih =>
    obtain ⟨leaf, next⟩ := ih allowed.1
    exact ⟨leaf, fun result => ⟨next result, allowed.2⟩⟩

/-- The auxiliary primitive's effect point is separate from its return. Its
frame concerns byte journals only, not the process or descriptor state. -/
structure AuxiliaryLinearization (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (clientEndpoint serverEndpoint : Nat) where
  began : {α : Type} → Side → IO α → Nat → world → Prop
  committed : {α : Type} → Side → IO α → Nat → α → world → world → Prop
  returned : {α : Type} → Side → IO α → Nat → α → world → Prop
  bytes : ∀ {α} {side : Side} {operation : IO α} {token result before after},
    AuxiliaryPrimitive operation → committed side operation token result before after →
      Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before

inductive Cursor (world : Type) (α : Type) where
  | running (source : Script α)
  | pending {β : Type} (source : Script α) (operation : RawOperation β) (resume : β → Script α)
      (token : Nat) (calledAt : world) (selected : Script.Awaits source operation resume)
  | committed {β : Type} (source : Script α) (operation : RawOperation β) (resume : β → Script α)
      (token : Nat) (calledAt : world) (result : β) (selected : Script.Awaits source operation resume)
  | auxiliaryPending {β : Type} (source : Script α) (operation : IO β) (resume : β → Script α)
      (token : Nat) (calledAt : world) (selected : Script.Auxiliary source operation resume)
  | auxiliaryCommitted {β : Type} (source : Script α) (operation : IO β) (resume : β → Script α)
      (token : Nat) (calledAt : world) (result : β) (selected : Script.Auxiliary source operation resume)

def Cursor.source : Cursor world α → Script α
  | .running source | .pending source .. | .committed source .. |
      .auxiliaryPending source .. | .auxiliaryCommitted source .. => source

def Cursor.Allowed (side : Side) (cursor : Cursor world α) : Prop := Only side cursor.source

inductive Cursor.Step (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (side : Side) :
    Cursor world α → world → Cursor world α → world → Prop where
  | reduce (source next : Script α) (reduced : Script.Reduce source next) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side (.running source) state (.running next) state
  | begin (source : Script α) (operation : RawOperation β) (resume : β → Script α) (token : Nat)
      (selected : Script.Awaits source operation resume) (started : native.began operation token state) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side (.running source) state
        (.pending source operation resume token state selected) state
  | commit (source : Script α) (operation : RawOperation β) (resume : β → Script α) (token : Nat)
      (calledAt : world) (result : β) (selected : Script.Awaits source operation resume)
      (committed : native.committed operation token result before after) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side
        (.pending source operation resume token calledAt selected) before
        (.committed source operation resume token calledAt result selected) after
  | finish (source : Script α) (operation : RawOperation β) (resume : β → Script α) (token : Nat)
      (calledAt : world) (result : β) (selected : Script.Awaits source operation resume)
      (returned : native.returned operation token result state)
      (executed : (io side).execute operation.invoke calledAt result state) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side
        (.committed source operation resume token calledAt result selected) state (.running (resume result)) state
  | auxiliaryBegin (source : Script α) (operation : IO β) (resume : β → Script α) (token : Nat)
      (selected : Script.Auxiliary source operation resume) (started : auxiliary.began side operation token state) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side (.running source) state
        (.auxiliaryPending source operation resume token state selected) state
  | auxiliaryCommit (source : Script α) (operation : IO β) (resume : β → Script α) (token : Nat)
      (calledAt : world) (result : β) (selected : Script.Auxiliary source operation resume)
      (committed : auxiliary.committed side operation token result before after) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side
        (.auxiliaryPending source operation resume token calledAt selected) before
        (.auxiliaryCommitted source operation resume token calledAt result selected) after
  | auxiliaryFinish (source : Script α) (operation : IO β) (resume : β → Script α) (token : Nat)
      (calledAt : world) (result : β) (selected : Script.Auxiliary source operation resume)
      (returned : auxiliary.returned side operation token result state)
      (executed : (io side).execute operation calledAt result state) :
      Step io view process clientEndpoint serverEndpoint native auxiliary side
        (.auxiliaryCommitted source operation resume token calledAt result selected) state (.running (resume result)) state

theorem Cursor.Step.allowed (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (side : Side)
    (initial final : Cursor world α) (before after : world)
    (step : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary side initial before final after)
    (allowed : initial.Allowed side) : final.Allowed side := by
  cases step with
  | reduce source next reduced => exact Only.reduce side source next reduced allowed
  | begin | commit | auxiliaryBegin | auxiliaryCommit => exact allowed
  | finish source operation resume token calledAt result selected returned executed =>
    exact (Only.awaits side source operation resume selected allowed).2 result
  | auxiliaryFinish source operation resume token calledAt result selected returned executed =>
    exact (Only.auxiliary side source operation resume selected allowed).2 result

theorem Cursor.Step.journals (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (side : Side)
    (initial final : Cursor world α) (before after : world)
    (step : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary side initial before final after)
    (allowed : initial.Allowed side) :
    Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before ∨
      ∃ (β : Type) (operation : RawOperation β) (result : β), operation.side = side ∧
        Commit operation result (Journals.observe view clientEndpoint serverEndpoint before)
          (Journals.observe view clientEndpoint serverEndpoint after) := by
  cases step with
  | reduce | begin | finish | auxiliaryBegin | auxiliaryFinish => exact .inl rfl
  | commit source operation resume token calledAt result selected committed =>
    exact .inr ⟨_, operation, result, (Only.awaits side source operation resume selected allowed).1,
      native.commit_bytes committed⟩
  | auxiliaryCommit source operation resume token calledAt result selected committed =>
    exact .inl (auxiliary.bytes (Only.auxiliary side source operation resume selected allowed).1 committed)

theorem Cursor.Step.preserves_fifo (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (side : Side)
    (initial final : Cursor world α) (before after : world)
    (step : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary side initial before final after)
    (allowed : initial.Allowed side) (fifo : (Journals.observe view clientEndpoint serverEndpoint before).Fifo) :
    (Journals.observe view clientEndpoint serverEndpoint after).Fifo := by
  rcases step.journals io view process clientEndpoint serverEndpoint native auxiliary side _ _ _ _ allowed with
    same | ⟨β, operation, result, _, committed⟩
  · exact same ▸ fifo
  · exact commit_preserves_fifo operation result _ _ fifo committed

theorem commit_peer_sent (side : Side) (operation : RawOperation α) (result : α)
    (before after : Journals) (owner : operation.side = side) (committed : Commit operation result before after) :
    after.sent side.peer = before.sent side.peer := by
  cases operation with
  | read actual descriptor maximum =>
    cases owner
    cases result with
    | error error => exact committed ▸ rfl
    | ok bytes =>
      obtain ⟨_, _, rfl⟩ := committed
      cases actual <;> rfl
  | write actual descriptor bytes offset count =>
    cases owner
    cases result with
    | error error => exact committed ▸ rfl
    | ok written =>
      obtain ⟨_, _, rfl⟩ := committed
      cases actual <;> rfl

theorem Cursor.Step.peer_sent (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (side : Side)
    (initial final : Cursor world α) (before after : world)
    (step : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary side initial before final after)
    (allowed : initial.Allowed side) :
    (Journals.observe view clientEndpoint serverEndpoint after).sent side.peer =
      (Journals.observe view clientEndpoint serverEndpoint before).sent side.peer := by
  rcases step.journals io view process clientEndpoint serverEndpoint native auxiliary side _ _ _ _ allowed with
    same | ⟨β, operation, result, owner, committed⟩
  · exact congrArg (fun journals => journals.sent side.peer) same
  · exact commit_peer_sent side operation result _ _ owner committed

structure Duplex (world : Type) (α β : Type) where
  client : Cursor world α
  server : Cursor world β

def Duplex.Allowed (current : Duplex world α β) : Prop :=
  current.client.Allowed .client ∧ current.server.Allowed .server

inductive Duplex.Step (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (ambient : world → world → Prop) :
    Duplex world α β → world → Duplex world α β → world → Prop where
  | client : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary .client
      current.client before next after →
      Step io view process clientEndpoint serverEndpoint native auxiliary ambient current before {current with client := next} after
  | server : Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary .server
      current.server before next after →
      Step io view process clientEndpoint serverEndpoint native auxiliary ambient current before {current with server := next} after
  | ambient : ambient before after →
      Step io view process clientEndpoint serverEndpoint native auxiliary ambient current before current after

inductive Duplex.History (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (ambient : world → world → Prop) :
    Duplex world α β → world → Duplex world α β → world → Prop where
  | initial : History io view process clientEndpoint serverEndpoint native auxiliary ambient state snapshot state snapshot
  | next : History io view process clientEndpoint serverEndpoint native auxiliary ambient first before previous middle →
      Step io view process clientEndpoint serverEndpoint native auxiliary ambient previous middle next after →
      History io view process clientEndpoint serverEndpoint native auxiliary ambient first before next after

/-- All four journals remain FIFO under the original source continuations and
the distinct native begin, commit, and return events. -/
theorem source_history_fifo (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (ambient : world → world → Prop)
    (silent : ∀ before after, ambient before after →
      Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before)
    (first final : Duplex world α β) (before after : world)
    (allowed : first.Allowed) (fifo : (Journals.observe view clientEndpoint serverEndpoint before).Fifo)
    (history : Duplex.History io view process clientEndpoint serverEndpoint native auxiliary ambient first before final after) :
    final.Allowed ∧ (Journals.observe view clientEndpoint serverEndpoint after).Fifo := by
  induction history with
  | initial => exact ⟨allowed, fifo⟩
  | next history step ih =>
    obtain ⟨valid, ordered⟩ := ih
    cases step with
    | client stepped => exact ⟨⟨stepped.allowed io view process clientEndpoint serverEndpoint native auxiliary .client
        _ _ _ _ valid.1, valid.2⟩,
        stepped.preserves_fifo io view process clientEndpoint serverEndpoint native auxiliary .client _ _ _ _ valid.1 ordered⟩
    | server stepped => exact ⟨⟨valid.1, stepped.allowed io view process clientEndpoint serverEndpoint native auxiliary .server
        _ _ _ _ valid.2⟩,
        stepped.preserves_fifo io view process clientEndpoint serverEndpoint native auxiliary .server _ _ _ _ valid.2 ordered⟩
    | ambient changed => exact ⟨valid, silent _ _ changed ▸ ordered⟩

/-- A peer can consume committed bytes while the owner is still suspended,
but it cannot append to the owner's outgoing journal. -/
inductive PeerHistory (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (ambient : world → world → Prop)
    (side : Side) : Cursor world α → world → Cursor world α → world → Prop where
  | initial : PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side cursor state cursor state
  | step : PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side first before current middle →
      Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary side current middle next after →
      PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side first before next after
  | ambient : PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side first before cursor middle →
      ambient middle after →
      PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side first before cursor after

theorem peer_history_preserves_sent (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : AuxiliaryLinearization io view clientEndpoint serverEndpoint) (ambient : world → world → Prop)
    (silent : ∀ before after, ambient before after →
      Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before)
    (side : Side) (first final : Cursor world α) (before after : world) (allowed : first.Allowed side)
    (history : PeerHistory io view process clientEndpoint serverEndpoint native auxiliary ambient side first before final after) :
    final.Allowed side ∧ (Journals.observe view clientEndpoint serverEndpoint after).sent side.peer =
      (Journals.observe view clientEndpoint serverEndpoint before).sent side.peer := by
  induction history with
  | initial => exact ⟨allowed, rfl⟩
  | step history step ih =>
    exact ⟨step.allowed io view process clientEndpoint serverEndpoint native auxiliary side _ _ _ _ ih.1,
      (step.peer_sent io view process clientEndpoint serverEndpoint native auxiliary side _ _ _ _ ih.1).trans ih.2⟩
  | ambient history changed ih =>
    exact ⟨ih.1, (congrArg (fun journals => journals.sent side.peer) (silent _ _ changed)).trans ih.2⟩

end Process.SessionInterleaving
