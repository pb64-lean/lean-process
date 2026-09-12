module

public import Process.SessionOrigins
public import Process.SessionTerminal
import all Process.SessionScript
import all Process.SessionDuplex
import all Process.Guard.Client
import all Process.ChannelEpoch
import all Process.SessionInterleaving
import all Process.SessionTerminal
import all Process.SessionSource

public section

namespace Process.SessionClientCursor

open Process.Effect ProcessGuard ProcessGuard.Posix Process.Guard.Client Process.Guard.Client.Client
open Process.SessionDuplex Process.SessionScript
open Process.SessionSource

variable {world : Type}

/-- Each IO child is the actual action selected by the client request program. -/
inductive Child : RequestEffects.Operation α → Script α → Prop where
  | write (descriptor : Fd) (bytes : ByteArray) : Child (.write descriptor bytes) (writeScript .client descriptor bytes)
  | read (descriptor : Fd) : Child (.read descriptor) (replyScript descriptor)
  | close (descriptor : Fd) : Child (.close descriptor) (closeScript descriptor)

theorem Child.execution (io : MonadSemantics IO world) (memory : Memory.Boundary ProtocolState world io)
    (operation : RequestEffects.Operation α) (script : Script α) (child : Child operation script)
    (before after : world × ProtocolState) (result : α)
    (executed : RequestEffects.Executed memory.atomic operation before result after) :
    after.2 = before.2 ∧ io.execute script.interpret before.1 result after.1 := by
  have observed := ChannelEpoch.client_invoke_refines io memory executed
  cases child with
  | write descriptor bytes => rw [write_source]; exact observed
  | read descriptor => rw [reply_source]; exact observed
  | close descriptor => rw [SessionScript.close_source]; exact observed

theorem Child.allowed (operation : RequestEffects.Operation α) (script : Script α) (child : Child operation script) :
    SessionInterleaving.Only .client script := by
  cases child with
  | write descriptor bytes => exact SessionInterleaving.write_only .client descriptor bytes
  | read descriptor => exact SessionInterleaving.reply_only descriptor
  | close descriptor => exact SessionInterleaving.close_only .client descriptor

inductive Cursor (world : Type) (root : Program RequestEffects.Operation α) where
  | running (source : ProgramCursor root)
  | publishing (state : ProtocolState) (call : SuspendedCall root (.publish state))
  | published (state : ProtocolState) (call : SuspendedCall root (.publish state))
  | child {β : Type} (operation : RequestEffects.Operation β) (script : Script β)
      (selected : Child operation script) (call : SuspendedCall root operation)
      (started : world) (cursor : SessionInterleaving.Cursor world β)

def Cursor.trace {root : Program RequestEffects.Operation α} : Cursor world root → List (Event RequestEffects.Operation)
  | .running source => source.trace
  | .publishing _ call | .published _ call | .child _ _ _ call _ _ => call.trace

def Cursor.ChildAllowed {root : Program RequestEffects.Operation α} : Cursor world root → Prop
  | .child _ _ _ _ _ cursor => cursor.Allowed .client
  | _ => True

structure State (world : Type) (root : Program RequestEffects.Operation α) where
  protocol : ProtocolState
  cursor : Cursor world root

/-- Publication has its own commit event. If a set throws after publication,
the mutex history retains the published value even without a returned call. -/
inductive Step (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    {root : Program RequestEffects.Operation α} : State world root → world → State world root → world → Prop where
  | publishBegin {atWorld : world} (current : ProtocolState) (source : ProgramCursor root) (state : ProtocolState)
      (next : Unit → Program RequestEffects.Operation α) (selected : source.residual = .call (.publish state) next) :
      Step io view process clientEndpoint serverEndpoint native auxiliary ⟨current, .running source⟩ atWorld
        ⟨current, .publishing state ⟨source.trace, next, selected ▸ source.reached⟩⟩ atWorld
  | publishCommit {atWorld : world} (current state : ProtocolState) (call : SuspendedCall root (.publish state)) :
      Step io view process clientEndpoint serverEndpoint native auxiliary ⟨current, .publishing state call⟩ atWorld
        ⟨state, .published state call⟩ atWorld
  | publishReturn {atWorld : world} (state : ProtocolState) (call : SuspendedCall root (.publish state)) :
      Step io view process clientEndpoint serverEndpoint native auxiliary ⟨state, .published state call⟩ atWorld
        ⟨state, .running (call.resume ())⟩ atWorld
  | childBegin {atWorld : world} (current : ProtocolState) (source : ProgramCursor root) (operation : RequestEffects.Operation β)
      (script : Script β) (child : Child operation script) (next : β → Program RequestEffects.Operation α)
      (selected : source.residual = .call operation next) :
      Step io view process clientEndpoint serverEndpoint native auxiliary ⟨current, .running source⟩ atWorld
        ⟨current, .child operation script child ⟨source.trace, next, selected ▸ source.reached⟩ atWorld (.running script)⟩ atWorld
  | childStep (current : ProtocolState) (operation : RequestEffects.Operation β) (script : Script β)
      (child : Child operation script) (call : SuspendedCall root operation) (started : world)
      (before after : SessionInterleaving.Cursor world β)
      (step : SessionInterleaving.Cursor.Step io view process clientEndpoint serverEndpoint native auxiliary
        .client before first after last) :
      Step io view process clientEndpoint serverEndpoint native auxiliary
        ⟨current, .child operation script child call started before⟩ first
        ⟨current, .child operation script child call started after⟩ last
  | childReturn {atWorld : world} (current : ProtocolState) (operation : RequestEffects.Operation β) (script : Script β)
      (child : Child operation script) (call : SuspendedCall root operation) (started : world) (result : β)
      (execution : (io .client).execute script.interpret started result atWorld) :
      Step io view process clientEndpoint serverEndpoint native auxiliary
        ⟨current, .child operation script child call started (.running (.pure result))⟩ atWorld
        ⟨current, .running (call.resume result)⟩ atWorld

theorem Step.allowed (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    {root : Program RequestEffects.Operation α} (initial final : State world root) (before after : world)
    (step : Step io view process clientEndpoint serverEndpoint native auxiliary initial before final after)
    (allowed : initial.cursor.ChildAllowed) : final.cursor.ChildAllowed := by
  cases step with
  | publishBegin | publishCommit | publishReturn | childReturn => trivial
  | childBegin current source operation script child next selected => exact child.allowed _ _
  | childStep current operation script child call started before after step =>
    exact step.allowed io view process clientEndpoint serverEndpoint native auxiliary .client _ _ _ _ allowed

theorem Step.preserves_fifo (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    {root : Program RequestEffects.Operation α} (initial final : State world root) (before after : world)
    (step : Step io view process clientEndpoint serverEndpoint native auxiliary initial before final after)
    (allowed : initial.cursor.ChildAllowed) (fifo : (Journals.observe view clientEndpoint serverEndpoint before).Fifo) :
    (Journals.observe view clientEndpoint serverEndpoint after).Fifo := by
  cases step with
  | publishBegin | publishCommit | publishReturn | childBegin | childReturn => exact fifo
  | childStep current operation script child call started before after step =>
    exact step.preserves_fifo io view process clientEndpoint serverEndpoint native auxiliary .client _ _ _ _ allowed fifo

def updateOperation (state : ProtocolState) : {α : Type} → RequestEffects.Operation α → ProtocolState
  | _, .publish value => value
  | _, _ => state

def update (state : ProtocolState) (event : Event RequestEffects.Operation) : ProtocolState :=
  updateOperation state event.operation

def published (initial : ProtocolState) (trace : List (Event RequestEffects.Operation)) : ProtocolState :=
  trace.foldl update initial

def State.SourceCell {root : Program RequestEffects.Operation α} (initial : ProtocolState) (state : State world root) : Prop :=
  match state.cursor with
  | .published value _ => state.protocol = value
  | _ => state.protocol = published initial state.cursor.trace

theorem Step.source_cell (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    {root : Program RequestEffects.Operation α} (initial : ProtocolState)
    (before after : State world root) (first last : world)
    (step : Step io view process clientEndpoint serverEndpoint native auxiliary before first after last)
    (cell : before.SourceCell initial) : after.SourceCell initial := by
  cases step with
  | publishBegin | childBegin | childStep => exact cell
  | publishCommit => rfl
  | publishReturn =>
    simp only [State.SourceCell, Cursor.trace, SuspendedCall.resume, published, List.foldl_append, List.foldl_cons,
      List.foldl_nil, update, updateOperation]
  | childReturn current operation script child call started result execution =>
    cases child <;>
      simpa only [State.SourceCell, Cursor.trace, SuspendedCall.resume, published, List.foldl_append, List.foldl_cons,
        List.foldl_nil, update, updateOperation] using cell

inductive History (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    {root : Program RequestEffects.Operation α} : State world root → world → State world root → world → Prop where
  | initial : History io view process clientEndpoint serverEndpoint native auxiliary state atWorld state atWorld
  | next : History io view process clientEndpoint serverEndpoint native auxiliary first before middle between →
      Step io view process clientEndpoint serverEndpoint native auxiliary middle between next after →
      History io view process clientEndpoint serverEndpoint native auxiliary first before next after

def start (root : Program RequestEffects.Operation α) (initial : ProtocolState) : State world root :=
  ⟨initial, .running ⟨[], root, .here⟩⟩

theorem client_history_source_cell (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (root : Program RequestEffects.Operation α) (initial : ProtocolState)
    (final : State world root) (before after : world)
    (history : History io view process clientEndpoint serverEndpoint native auxiliary (start root initial) before final after) :
    final.SourceCell initial := by
  have begins : (start (world := world) root initial).SourceCell initial := rfl
  induction history with
  | initial => exact begins
  | next history step ih => exact step.source_cell io view process clientEndpoint serverEndpoint native auxiliary initial _ _ _ _ ih

private theorem no_channel_in_fail (descriptor : Fd) (state : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) (operation : RequestEffects.Operation α)
    (channel : SessionTerminal.ChannelCall operation)
    (invoked : Process.Effect.Invokes (RequestEffects.fail descriptor state error) trace operation) : False := by
  cases invoked with
  | here => exact channel
  | step rest =>
    cases rest with
    | here => exact channel
    | step rest => cases rest

theorem channel_invocation_awaits (descriptor : Fd) (initial : ProtocolState) (request : Request)
    (trace : List (Event RequestEffects.Operation)) (operation : RequestEffects.Operation α)
    (channel : SessionTerminal.ChannelCall operation)
    (invoked : Process.Effect.Invokes (RequestEffects.program descriptor initial request) trace operation) :
    (published initial trace).phase = .awaiting := by
  unfold RequestEffects.program at invoked
  split at invoked
  · cases invoked
  · unfold RequestEffects.transaction at invoked
    split at invoked
    · cases invoked
    · rename_i awaiting began
      have phase := (ProtocolState.begin_issues_exactly_one initial awaiting began).1
      cases invoked with
      | here => exact False.elim channel
      | step afterPublish =>
        cases afterPublish with
        | here => exact phase
        | step afterWrite =>
          rename_i written
          cases written with
          | error error => exact False.elim (no_channel_in_fail _ _ _ _ _ channel afterWrite)
          | ok value =>
            cases value
            cases afterWrite with
            | here => exact phase
            | step afterRead =>
              dsimp only at afterRead
              split at afterRead
              · exact False.elim (no_channel_in_fail _ _ _ _ _ channel afterRead)
              · split at afterRead
                · cases afterRead with
                  | here => exact False.elim channel
                  | step rest => cases rest
                · cases afterRead with
                  | here => exact False.elim channel
                  | step rest => cases rest
                · exact False.elim (no_channel_in_fail _ _ _ _ _ channel afterRead)

/-- Every active write or reply reader belongs to an already-published
awaiting epoch of the original request source. -/
theorem active_channel_awaiting (io : Side → MonadSemantics IO world)
    (view : SessionSource.DuplexView world) (process : Side → Nat) (clientEndpoint serverEndpoint : Nat)
    (native : NativeLinearization world io view process clientEndpoint serverEndpoint)
    (auxiliary : SessionInterleaving.AuxiliaryLinearization io view clientEndpoint serverEndpoint)
    (descriptor : Fd) (initial : ProtocolState) (request : Request)
    (operation : RequestEffects.Operation α) (script : Script α) (child : Child operation script)
    (call : SuspendedCall (RequestEffects.program descriptor initial request) operation)
    (current : ProtocolState) (started before after : world) (cursor : SessionInterleaving.Cursor world α)
    (channel : SessionTerminal.ChannelCall operation)
    (history : History io view process clientEndpoint serverEndpoint native auxiliary
      (start (RequestEffects.program descriptor initial request) initial) before
      ⟨current, .child operation script child call started cursor⟩ after) :
    current.phase = .awaiting := by
  have cell := client_history_source_cell io view process clientEndpoint serverEndpoint native auxiliary
    (RequestEffects.program descriptor initial request) initial _ before after history
  change current = published initial call.trace at cell
  rw [cell]
  exact channel_invocation_awaits descriptor initial request call.trace operation channel call.original_invocation

private def Publishes (state : ProtocolState) : {α : Type} → RequestEffects.Operation α → Prop
  | _, .publish actual => actual = state
  | _, _ => False

private theorem fail_cannot_publish_ready (descriptor : Fd) (state published : ProtocolState) (error : Error)
    (trace : List (Event RequestEffects.Operation)) (ready : published.phase = .ready)
    (invoked : InvokesWhere (Publishes published) (RequestEffects.fail descriptor state error) trace) : False := by
  cases invoked with
  | here same =>
    change state.fail = published at same
    rw [← same] at ready
    rcases state with ⟨phase, issued, settled, accounting⟩
    cases phase <;> cases ready
  | step remaining =>
    cases remaining with
    | here impossible => exact impossible
    | step rest => cases rest

structure Settlement (descriptor : Fd) (initial : ProtocolState) (request : Request)
    (state : ProtocolState) (trace : List (Event RequestEffects.Operation)) where
  awaiting : ProtocolState
  reply : Reply
  received : {result : Except Error Reply // ∃ trace,
    (ReplyEffects.machine descriptor).Executes ResponseAccumulator.empty trace result}
  began : initial.beginRequest = .ok awaiting
  value : received.val = .ok reply
  settled : state = awaiting.settle
  accepted : (∃ result, checkReply request reply = .ok result) ∨
    ∃ rejected error, checkReply request reply = .error (.rejected rejected error)
  earlier : trace = [⟨_, .publish awaiting, ()⟩, ⟨_, .write descriptor request.encode, .ok ()⟩,
    ⟨_, .read descriptor, received⟩]

/-- A ready publication is reachable only after the request's write and
successful reply parse, including a checked server rejection. -/
theorem ready_publication_has_reply (descriptor : Fd) (initial state : ProtocolState) (request : Request)
    (trace : List (Event RequestEffects.Operation)) (ready : state.phase = .ready)
    (invoked : Process.Effect.Invokes (RequestEffects.program descriptor initial request) trace (.publish state)) :
    Nonempty (Settlement descriptor initial request state trace) := by
  have selected := SessionOrigins.invokes_where _ _ _ (Publishes state) invoked rfl
  clear invoked
  unfold RequestEffects.program at selected
  split at selected
  · cases selected
  · unfold RequestEffects.transaction at selected
    split at selected
    · cases selected
    · rename_i awaiting began
      cases selected with
      | here same =>
        change awaiting = state at same
        have phase := (ProtocolState.begin_issues_exactly_one initial awaiting began).1
        rw [same, ready] at phase
        cases phase
      | step afterPublish =>
        rename_i publishedUnit
        cases publishedUnit
        cases afterPublish with
        | here impossible => exact False.elim impossible
        | step afterWrite =>
          rename_i written
          cases written with
          | error error => exact False.elim (fail_cannot_publish_ready _ _ _ _ _ ready afterWrite)
          | ok unitValue =>
            cases unitValue
            cases afterWrite with
            | here impossible => exact False.elim impossible
            | step afterRead =>
              rename_i received
              dsimp only at afterRead
              split at afterRead
              · exact False.elim (fail_cannot_publish_ready _ _ _ _ _ ready afterRead)
              · rename_i reply value
                split at afterRead
                · rename_i result accepted
                  cases afterRead with
                  | here same => exact ⟨⟨awaiting, reply, received, began, value, same.symm, .inl ⟨result, accepted⟩, rfl⟩⟩
                  | step rest => cases rest
                · rename_i rejected error accepted
                  cases afterRead with
                  | here same => exact ⟨⟨awaiting, reply, received, began, value, same.symm, .inr ⟨rejected, error, accepted⟩, rfl⟩⟩
                  | step rest => cases rest
                · exact False.elim (fail_cannot_publish_ready _ _ _ _ _ ready afterRead)

inductive SourcePrefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (client : Client) (request : Request) (before after : world × ProtocolState) : Prop where
  | initial (unchanged : after = before)
  | completed (trace : List (Event RequestEffects.Operation)) (result : Except Error Result)
      (followed : Executes (RequestEffects.program client.descriptor before.2 request) trace result)
      (observed : Observes (ChannelEpoch.ClientStep io) before trace after)
  | publication (trace : List (Event RequestEffects.Operation)) (value : ProtocolState)
      (calledAt : world × ProtocolState)
      (selected : Process.Effect.Invokes (RequestEffects.program client.descriptor before.2 request) trace (.publish value))
      (observed : Observes (ChannelEpoch.ClientStep io) before trace calledAt)
      (worldUnchanged : after.1 = calledAt.1) (cell : after.2 = calledAt.2 ∨ after.2 = value)
  | ioChild {α : Type} (trace : List (Event RequestEffects.Operation)) (operation : RequestEffects.Operation α)
      (script : Script α) (child : Child operation script) (calledAt : world × ProtocolState)
      (selected : Process.Effect.Invokes (RequestEffects.program client.descriptor before.2 request) trace operation)
      (observed : Observes (ChannelEpoch.ClientStep io) before trace calledAt)
      (cellUnchanged : after.2 = calledAt.2)
      (progressed : Script.Prefix io partialIO script calledAt.1 after.1)

private theorem observations_refine (io : MonadSemantics IO world)
    (memory : Memory.Boundary ProtocolState world io)
    (before after : world × ProtocolState) (trace : List (Event RequestEffects.Operation))
    (observed : Observes (fun first operation result last =>
      memory.atomic.execute (RequestEffects.invoke operation) first result last) before trace after) :
    Observes (ChannelEpoch.ClientStep io) before trace after := by
  induction observed with
  | nil => exact .nil
  | cons step rest ih => exact .cons (ChannelEpoch.client_invoke_refines io memory step) ih

private theorem program_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (progressed : partialMemory.atomic.progress
      ((RequestEffects.program client.descriptor before.2 request).interpret RequestEffects.invoke) before after) :
    SourcePrefix io partialIO client request before after := by
  cases Program.interpret_prefix memory.atomic partialMemory.atomic RequestEffects.invoke
      (RequestEffects.program client.descriptor before.2 request) before after progressed with
  | completed trace result followed observed =>
    exact .completed trace result followed (observations_refine io memory before after trace observed)
  | invoking trace operation calledAt selected observed active =>
    have prior := observations_refine io memory before calledAt trace observed
    cases operation with
    | publish value =>
      exact .publication trace value calledAt selected prior
        (partialMemory.set_inv active) (partialMemory.set_value active)
    | write descriptor bytes =>
      apply SourcePrefix.ioChild trace (.write descriptor bytes) (writeScript .client descriptor bytes)
        (.write descriptor bytes) calledAt selected prior (partialMemory.lift_value active)
      apply Script.interpret_prefix io partialIO runtime partialRuntime
      rw [write_source]
      exact partialMemory.lift_inv active
    | read descriptor =>
      apply SourcePrefix.ioChild trace (.read descriptor) (replyScript descriptor)
        (.read descriptor) calledAt selected prior (partialMemory.lift_value active)
      apply Script.interpret_prefix io partialIO runtime partialRuntime
      rw [reply_source]
      exact partialMemory.lift_inv active
    | close descriptor =>
      apply SourcePrefix.ioChild trace (.close descriptor) (closeScript descriptor)
        (.close descriptor) calledAt selected prior (partialMemory.lift_value active)
      apply Script.interpret_prefix io partialIO runtime partialRuntime
      rw [SessionScript.close_source]
      exact partialMemory.lift_inv active

/-- Every actual finite request-body execution reaches one original source
cursor, including an unreturned reference publication or a suspended IO child. -/
theorem request_body_source_prefix (io : MonadSemantics IO world) (partialIO : PrefixSemantics IO io)
    (runtime : Machine.LoopBoundary io) (partialRuntime : Machine.PrefixLoopBoundary io partialIO)
    (memory : Memory.Boundary ProtocolState world io)
    (partialMemory : Memory.PrefixBoundary ProtocolState world io memory partialIO)
    (client : Client) (request : Request) (before after : world × ProtocolState)
    (progressed : partialMemory.atomic.progress (ClientOperation.invoke (client := client) (.request request)) before after) :
    SourcePrefix io partialIO client request before after := by
  rcases partialMemory.atomic.bind_inv progressed with reading | ⟨readAt, current, read, continued⟩
  · exact .initial (partialMemory.get_inv reading)
  · obtain ⟨same, unchanged⟩ := memory.get_inv read
    subst current; subst readAt
    rcases partialMemory.atomic.bind_inv continued with interpreting | ⟨doneAt, checked, interpreted, projected⟩
    · exact program_source_prefix io partialIO runtime partialRuntime memory partialMemory client request before after interpreting
    · have same := partialMemory.atomic.pure_inv projected
      subst after
      exact program_source_prefix io partialIO runtime partialRuntime memory partialMemory client request before doneAt
        (partialMemory.atomic.returned interpreted)

end Process.SessionClientCursor
