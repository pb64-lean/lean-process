module

public import Process.SessionSource

public section

namespace Process.SessionDuplex

open Process.Effect ProcessGuard ProcessGuard.Posix

/-- A residual is reached by following the original program's continuations. -/
inductive Reaches {Op : Type → Type} {α : Type} :
    Program Op α → List (Event Op) → Program Op α → Prop where
  | here : Reaches program [] program
  | step : Reaches (next result) tail residual →
      Reaches (.call operation next) (⟨_, operation, result⟩ :: tail) residual

theorem Reaches.append {Op : Type → Type} {α : Type}
    {root middle final : Program Op α} {first rest : List (Event Op)}
    (earlier : Reaches root first middle) (suffix : Reaches middle rest final) :
    Reaches root (first ++ rest) final := by
  induction earlier with
  | here => exact suffix
  | step earlier ih => exact .step (ih suffix)

theorem Reaches.finish {Op : Type → Type} {α : Type}
    {root residual : Program Op α} {earlier trace : List (Event Op)} {returned : α}
    (reached : Reaches root earlier residual) (finished : Executes residual trace returned) :
    Executes root (earlier ++ trace) returned := by
  induction reached with
  | here => exact finished
  | step reached ih => exact .call (ih finished)

theorem Reaches.invokes {Op : Type → Type} {α β : Type}
    {root : Program Op α} {operation : Op β} {next : β → Program Op α} {earlier : List (Event Op)}
    (reached : Reaches root earlier (.call operation next)) : Invokes root earlier operation := by
  generalize residualEq : Program.call operation next = residual at reached
  induction reached with
  | here => cases residualEq; exact .here
  | step reached ih => exact .step (ih residualEq)

theorem invocation_has_residual {Op : Type → Type} {α β : Type}
    {root : Program Op α} {operation : Op β} {earlier : List (Event Op)}
    (invoked : Invokes root earlier operation) :
    ∃ next, Reaches root earlier (.call operation next) := by
  induction invoked with
  | here => exact ⟨_, .here⟩
  | step invoked ih => obtain ⟨next, reached⟩ := ih; exact ⟨next, .step reached⟩

structure ProgramCursor {Op : Type → Type} {α : Type} (root : Program Op α) where
  trace : List (Event Op)
  residual : Program Op α
  reached : Reaches root trace residual

def ProgramCursor.initial {Op : Type → Type} {α : Type} (root : Program Op α) : ProgramCursor root :=
  ⟨[], root, .here⟩

/-- A native call may commit bytes while its original continuation is suspended. -/
structure SuspendedCall {Op : Type → Type} {α β : Type} (root : Program Op α) (operation : Op β) where
  trace : List (Event Op)
  next : β → Program Op α
  reached : Reaches root trace (.call operation next)

def SuspendedCall.resume {Op : Type → Type} {α β : Type} {root : Program Op α}
    {operation : Op β} (call : SuspendedCall root operation) (returned : β) : ProgramCursor root :=
  ⟨call.trace ++ [⟨_, operation, returned⟩], call.next returned, call.reached.append (.step .here)⟩

theorem SuspendedCall.original_invocation {Op : Type → Type} {α β : Type} {root : Program Op α}
    {operation : Op β} (call : SuspendedCall root operation) : Invokes root call.trace operation :=
  call.reached.invokes

inductive MachineReaches {Op : Type → Type} {σ α : Type} (machine : Machine Op σ α) :
    σ → List (Event Op) → σ → Prop where
  | here : MachineReaches machine state [] state
  | step : Executes (machine.step state) earlier (.inr next) →
      MachineReaches machine next rest final → MachineReaches machine state (earlier ++ rest) final

theorem MachineReaches.invokes {Op : Type → Type} {σ α β : Type} {machine : Machine Op σ α}
    {initial current : σ} {earlier trace : List (Event Op)} {operation : Op β}
    (reached : MachineReaches machine initial earlier current)
    (invoked : Invokes (machine.step current) trace operation) :
    machine.Invokes initial (earlier ++ trace) operation := by
  induction reached with
  | here => exact .here invoked
  | step executed rest ih => simpa only [List.append_assoc] using Machine.Invokes.next executed (ih invoked)

structure MachineCursor {Op : Type → Type} {σ α : Type} (machine : Machine Op σ α) (initial : σ) where
  trace : List (Event Op)
  state : σ
  reached : MachineReaches machine initial trace state
  step : ProgramCursor (machine.step state)

theorem MachineCursor.original_invocation {Op : Type → Type} {σ α β : Type}
    {machine : Machine Op σ α} {initial : σ} (cursor : MachineCursor machine initial)
    (operation : Op β) (next : β → Program Op (α ⊕ σ))
    (pending : cursor.step.residual = .call operation next) :
    machine.Invokes initial (cursor.trace ++ cursor.step.trace) operation := by
  exact cursor.reached.invokes ((pending ▸ cursor.step.reached).invokes)

inductive Side where
  | client
  | server
deriving DecidableEq

def Side.peer : Side → Side
  | .client => .server
  | .server => .client

structure Journals where
  clientSent : List UInt8
  clientReceived : List UInt8
  serverSent : List UInt8
  serverReceived : List UInt8

def Journals.empty : Journals := ⟨[], [], [], []⟩

def Journals.sent (journals : Journals) : Side → List UInt8
  | .client => journals.clientSent
  | .server => journals.serverSent

def Journals.received (journals : Journals) : Side → List UInt8
  | .client => journals.clientReceived
  | .server => journals.serverReceived

def Journals.appendSent (journals : Journals) (side : Side) (bytes : List UInt8) : Journals :=
  match side with
  | .client => { journals with clientSent := journals.clientSent ++ bytes }
  | .server => { journals with serverSent := journals.serverSent ++ bytes }

def Journals.appendReceived (journals : Journals) (side : Side) (bytes : List UInt8) : Journals :=
  match side with
  | .client => { journals with clientReceived := journals.clientReceived ++ bytes }
  | .server => { journals with serverReceived := journals.serverReceived ++ bytes }

def Journals.Fifo (journals : Journals) : Prop :=
  journals.clientReceived.IsPrefix journals.serverSent ∧ journals.serverReceived.IsPrefix journals.clientSent

inductive RawOperation : Type → Type where
  | read (side : Side) (descriptor : Fd) (maximum : UInt32) : RawOperation (SysResult ByteArray)
  | write (side : Side) (descriptor : Fd) (bytes : ByteArray) (offset count : USize) : RawOperation (SysResult USize)

def RawOperation.invoke : RawOperation α → IO α
  | .read _ descriptor maximum => Native.readRaw descriptor maximum
  | .write _ descriptor bytes offset count => Native.writeRaw descriptor bytes offset count

def RawOperation.side : RawOperation α → Side
  | .read side _ _ | .write side _ _ _ _ => side

def RawOperation.descriptor : RawOperation α → Fd
  | .read _ descriptor _ | .write _ descriptor _ _ _ => descriptor

/-- A commit changes one journal. Reads consume the peer's available prefix;
short writes append exactly their committed slice. Invocation and return do not
change these journals. -/
def Commit : {α : Type} → RawOperation α → α → Journals → Journals → Prop
  | _, .read side _ maximum, .ok bytes, before, after =>
      bytes.size ≤ maximum.toNat ∧
      (before.received side ++ bytes.toList).IsPrefix (before.sent side.peer) ∧
      after = before.appendReceived side bytes.toList
  | _, .write side _ bytes offset count, .ok written, before, after =>
      written.toNat ≤ count.toNat ∧ offset.toNat + written.toNat ≤ bytes.size ∧
      after = before.appendSent side ((bytes.toList.drop offset.toNat).take written.toNat)
  | _, .read .., .error _, before, after => after = before
  | _, .write .., .error _, before, after => after = before

theorem commit_preserves_fifo (operation : RawOperation α) (returned : α) (before after : Journals)
    (initial : before.Fifo) (committed : Commit operation returned before after) : after.Fifo := by
  cases operation with
  | read side descriptor maximum =>
    cases returned with
    | error error => exact committed ▸ initial
    | ok bytes =>
      obtain ⟨_, consumed, rfl⟩ := committed
      cases side with
      | client => exact ⟨consumed, initial.2⟩
      | server => exact ⟨initial.1, consumed⟩
  | write side descriptor bytes offset count =>
    cases returned with
    | error error => exact committed ▸ initial
    | ok written =>
      obtain ⟨_, _, rfl⟩ := committed
      cases side with
      | client => exact ⟨initial.1, initial.2.trans (List.prefix_append _ _)⟩
      | server => exact ⟨initial.1.trans (List.prefix_append _ _), initial.2⟩

theorem commits_preserve_fifo (before after : Journals) (trace : List (Event RawOperation))
    (initial : before.Fifo)
    (observed : Observes (fun before operation returned after => Commit operation returned before after)
      before trace after) : after.Fifo := by
  exact observes_preserves _ Journals.Fifo (fun ready committed => commit_preserves_fifo _ _ _ _ ready committed)
    initial observed

theorem initialized_commits_fifo (after : Journals) (trace : List (Event RawOperation))
    (observed : Observes (fun before operation returned after => Commit operation returned before after)
      Journals.empty trace after) :
    after.clientReceived.IsPrefix after.serverSent ∧ after.serverReceived.IsPrefix after.clientSent :=
  commits_preserve_fifo _ _ _ ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩ observed

def Journals.observe (view : SessionSource.DuplexView world) (clientEndpoint serverEndpoint : Nat)
    (state : world) : Journals :=
  ⟨view.sent clientEndpoint state, view.received clientEndpoint state,
    view.sent serverEndpoint state, view.received serverEndpoint state⟩

def endpointAt (clientEndpoint serverEndpoint : Nat) : Side → Nat
  | .client => clientEndpoint
  | .server => serverEndpoint

/-- Native-call linearization for the two captured control endpoints. A commit
is distinct from invocation and return and retains the invocation's endpoint
when a descriptor is subsequently closed or reused. -/
structure NativeLinearization (world : Type)
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat) where
  began : {α : Type} → RawOperation α → Nat → world → Prop
  committed : {α : Type} → RawOperation α → Nat → α → world → world → Prop
  returned : {α : Type} → RawOperation α → Nat → α → world → Prop
  during : world → world → Prop
  distinct : clientEndpoint ≠ serverEndpoint
  peers : view.peer clientEndpoint = serverEndpoint ∧ view.peer serverEndpoint = clientEndpoint
  bound : ∀ {α} {operation : RawOperation α} {token before}, began operation token before →
    view.endpoint before (process operation.side) operation.descriptor =
      some (endpointAt clientEndpoint serverEndpoint operation.side)
  commit_origin : ∀ {α} {operation : RawOperation α} {token result before after},
    committed operation token result before after →
    ∃ invokedAt, began operation token invokedAt ∧ during invokedAt before
  commit_bytes : ∀ {α} {operation : RawOperation α} {token result before after},
    committed operation token result before after →
    Commit operation result (Journals.observe view clientEndpoint serverEndpoint before)
      (Journals.observe view clientEndpoint serverEndpoint after)
  completed : ∀ {α} {operation : RawOperation α} {before after result},
    view.endpoint before (process operation.side) operation.descriptor =
      some (endpointAt clientEndpoint serverEndpoint operation.side) →
    (io operation.side).execute operation.invoke before result after →
    ∃ token first last, began operation token before ∧ committed operation token result first last ∧
      returned operation token result after ∧ during before first ∧ during last after

/-- The source cursor advances only when the committed native result returns. -/
inductive NativeCursor {α : Type} (root : Program RawOperation α) where
  | running (cursor : ProgramCursor root)
  | pending {β : Type} (operation : RawOperation β) (token : Nat) (call : SuspendedCall root operation)
  | committed {β : Type} (operation : RawOperation β) (token : Nat) (returned : β)
      (call : SuspendedCall root operation)

def NativeCursor.trace {α : Type} {root : Program RawOperation α} : NativeCursor root → List (Event RawOperation)
  | .running cursor => cursor.trace
  | .pending _ _ call | .committed _ _ _ call => call.trace

inductive NativeCursor.Step {α : Type} {root : Program RawOperation α}
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint) (side : Side) :
    NativeCursor root → world → NativeCursor root → world → Prop where
  | invoke (cursor : ProgramCursor root) (operation : RawOperation β) (token : Nat)
      (next : β → Program RawOperation α) (pending : cursor.residual = .call operation next)
      (owner : operation.side = side) (began : native.began operation token state) :
      Step io view process clientEndpoint serverEndpoint native side (.running cursor) state
        (.pending operation token ⟨cursor.trace, next, pending ▸ cursor.reached⟩) state
  | commit (operation : RawOperation β) (token : Nat) (call : SuspendedCall root operation) (result : β)
      (committed : native.committed operation token result before after) :
      Step io view process clientEndpoint serverEndpoint native side (.pending operation token call) before
        (.committed operation token result call) after
  | return (operation : RawOperation β) (token : Nat) (call : SuspendedCall root operation) (result : β)
      (returned : native.returned operation token result state) :
      Step io view process clientEndpoint serverEndpoint native side (.committed operation token result call) state
        (.running (call.resume result)) state

theorem NativeCursor.Step.preserves_fifo {α : Type} {root : Program RawOperation α}
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint) (side : Side)
    (initial final : NativeCursor root) (before after : world)
    (execution : Step io view process clientEndpoint serverEndpoint native side initial before final after)
    (fifo : (Journals.observe view clientEndpoint serverEndpoint before).Fifo) :
    (Journals.observe view clientEndpoint serverEndpoint after).Fifo := by
  cases execution with
  | invoke => exact fifo
  | commit operation token call result committed =>
    exact commit_preserves_fifo operation result _ _ fifo (native.commit_bytes committed)
  | «return» => exact fifo

theorem committed_call_remains_source_linked {α β : Type} {root : Program RawOperation α}
    (operation : RawOperation β) (token : Nat) (result : β) (call : SuspendedCall root operation) :
    (NativeCursor.committed operation token result call).trace = call.trace ∧
      Invokes root call.trace operation ∧
      Reaches root (call.trace ++ [⟨_, operation, result⟩]) (call.next result) :=
  ⟨rfl, call.original_invocation, (call.resume result).reached⟩

structure DuplexCursor (clientRoot : Program RawOperation α) (serverRoot : Program RawOperation β) where
  client : NativeCursor clientRoot
  server : NativeCursor serverRoot

inductive DuplexCursor.Step {α β : Type}
    {clientRoot : Program RawOperation α} {serverRoot : Program RawOperation β}
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (ambient : world → world → Prop) :
    DuplexCursor clientRoot serverRoot → world → DuplexCursor clientRoot serverRoot → world → Prop where
  | client : NativeCursor.Step io view process clientEndpoint serverEndpoint native .client
      current.client before next after →
      Step io view process clientEndpoint serverEndpoint native ambient current before { current with client := next } after
  | server : NativeCursor.Step io view process clientEndpoint serverEndpoint native .server
      current.server before next after →
      Step io view process clientEndpoint serverEndpoint native ambient current before { current with server := next } after
  | ambient : ambient before after →
      Step io view process clientEndpoint serverEndpoint native ambient current before current after

inductive DuplexCursor.History {α β : Type}
    {clientRoot : Program RawOperation α} {serverRoot : Program RawOperation β}
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (ambient : world → world → Prop) :
    DuplexCursor clientRoot serverRoot → world → DuplexCursor clientRoot serverRoot → world → Prop where
  | initial : History io view process clientEndpoint serverEndpoint native ambient cursor state cursor state
  | next : History io view process clientEndpoint serverEndpoint native ambient initial first before middle →
      Step io view process clientEndpoint serverEndpoint native ambient before middle after last →
      History io view process clientEndpoint serverEndpoint native ambient initial first after last

theorem source_duplex_history_fifo {α β : Type}
    {clientRoot : Program RawOperation α} {serverRoot : Program RawOperation β}
    (io : Side → MonadSemantics IO world) (view : SessionSource.DuplexView world)
    (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (ambient : world → world → Prop)
    (silent : ∀ before after, ambient before after →
      Journals.observe view clientEndpoint serverEndpoint after = Journals.observe view clientEndpoint serverEndpoint before)
    (initial final : DuplexCursor clientRoot serverRoot) (before after : world)
    (started : (Journals.observe view clientEndpoint serverEndpoint before).Fifo)
    (history : DuplexCursor.History io view process clientEndpoint serverEndpoint native ambient initial before final after) :
    (view.received clientEndpoint after).IsPrefix (view.sent serverEndpoint after) ∧
      (view.received serverEndpoint after).IsPrefix (view.sent clientEndpoint after) := by
  change (Journals.observe view clientEndpoint serverEndpoint after).Fifo
  induction history with
  | initial => exact started
  | next history step ih =>
    cases step with
    | client step => exact step.preserves_fifo io view process clientEndpoint serverEndpoint native .client _ _ _ _ ih
    | server step => exact step.preserves_fifo io view process clientEndpoint serverEndpoint native .server _ _ _ _ ih
    | ambient changed => rw [silent _ _ changed]; exact ih

end Process.SessionDuplex
