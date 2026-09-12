module

public import ProcessGuard.CustodyEffects

@[expose] public section

namespace ProcessGuard.ControlEffects

open Process.Effect Posix

structure State (daemonPid : Pid) where
  heartbeat : HeartbeatWindow
  registrations : RegistrationInventory daemonPid

inductive Outcome (daemonPid : Pid) where
  | continue (state : State daemonPid)
  | fatal (state : State daemonPid)

inductive Operation (daemonPid : Pid) : Type → Type where
  | clock : Operation daemonPid (Except Errno UInt64)
  | send (descriptor : Fd) (response : Response) :
      Operation daemonPid (CustodyEffects.Checked (SendEffects.program descriptor response))
  | custody (descriptor : Fd) (inventory : RegistrationInventory daemonPid) (request : Request) :
      Operation daemonPid (CustodyEffects.Checked (CustodyEffects.program descriptor inventory request))

def invoke : {α : Type} → Operation daemonPid α → IO α
  | _, .clock => Posix.monotonicMilliseconds
  | _, .send descriptor response =>
      (SendEffects.program descriptor response).interpret SendEffects.invoke
  | _, .custody descriptor inventory request =>
      (CustodyEffects.program descriptor inventory request).interpret CustodyEffects.invoke

def respond (descriptor : Fd) (state : State daemonPid) (response : Response) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  .call (.send descriptor response) fun sent =>
    .done (if sent.val then .continue state else .fatal state)

def request (descriptor : Fd) (state : State daemonPid) :
    Request → Program (Operation daemonPid) (Outcome daemonPid)
  | .ping => .call .clock fun observed =>
      match observed with
      | .error _ => .done (.fatal state)
      | .ok now => match state.heartbeat.renew now with
        | .error _ => .done (.fatal state)
        | .ok heartbeat => .call (.send descriptor .ok) fun sent =>
            .done (if sent.val then .continue { state with heartbeat } else .fatal state)
  | command => .call (.custody descriptor state.registrations command) fun result =>
      .done (match result.val with
        | .continue registrations => .continue { state with registrations }
        | .fatal registrations => .fatal { state with registrations })

def frame (descriptor : Fd) (state : State daemonPid) (bytes : ByteArray) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  match parseRequestBytes bytes with
  | .error _ => respond descriptor state (.error Errno.invalidArgument.toNat)
  | .ok command => request descriptor state command

def run (descriptor : Fd) (state : State daemonPid) (bytes : ByteArray) :
    IO (CustodyEffects.Checked (frame descriptor state bytes)) :=
  (frame descriptor state bytes).interpret invoke

def Operation.Dispatches (descriptor : Fd) (inventory : RegistrationInventory daemonPid)
    (request : Request) : {α : Type} → Operation daemonPid α → Prop
  | _, .custody actualDescriptor actualInventory actualRequest =>
      actualDescriptor = descriptor ∧ actualInventory = inventory ∧ actualRequest = request
  | _, _ => False

theorem frame_dispatches_exact (descriptor : Fd) (state : State daemonPid)
    (bytes : ByteArray) (command dispatched : Request)
    (parsed : parseRequestBytes bytes = .ok command)
    (trace : List (Event (Operation daemonPid)))
    (invoked : InvokesWhere (Operation.Dispatches descriptor state.registrations dispatched)
      (frame descriptor state bytes) trace) :
    dispatched = command ∧ trace = [] := by
  simp only [frame, parsed] at invoked
  cases command <;> simp only [request] at invoked
  case ping =>
    cases invoked with
    | here impossible => cases impossible
    | step remaining =>
      dsimp only at remaining
      split at remaining
      · cases remaining
      · split at remaining
        · cases remaining
        · cases remaining with
          | here impossible => cases impossible
          | step remaining => cases remaining
  all_goals
    cases invoked with
    | here exact => exact ⟨exact.2.2.symm, rfl⟩
    | step remaining => cases remaining

theorem request_is_one_dispatch (descriptor : Fd) (state : State daemonPid)
    (command : Request) (notPing : command ≠ .ping) :
    request descriptor state command =
      .call (.custody descriptor state.registrations command) (fun result =>
        .done (match result.val with
          | .continue registrations => .continue { state with registrations }
          | .fatal registrations => .fatal { state with registrations })) := by
  cases command <;> simp_all [request]

namespace Frames

inductive Operation (daemonPid : Pid) : Type → Type where
  | dispatch (descriptor : Fd) (state : State daemonPid) (bytes : ByteArray) :
      Operation daemonPid (CustodyEffects.Checked (frame descriptor state bytes))

def invoke : {α : Type} → Operation daemonPid α → IO α
  | _, .dispatch descriptor state bytes => ControlEffects.run descriptor state bytes

def machine (descriptor : Fd) (frames : Array ByteArray) :
    Machine (Operation daemonPid) (Nat × State daemonPid) (Outcome daemonPid) where
  step current :=
    match frames[current.1]? with
    | none => .done (.inl (.continue current.2))
    | some bytes => .call (.dispatch descriptor current.2 bytes) fun returned =>
        .done (match returned.val with
          | .fatal state => .inl (.fatal state)
          | .continue state => .inr (current.1 + 1, state))

def run (descriptor : Fd) (state : State daemonPid) (frames : Array ByteArray) (index : Nat) :
    IO {value // ∃ trace, (machine descriptor frames).Executes (index, state) trace value} :=
  (machine descriptor frames).interpret invoke (index, state)

def Operation.Frame (bytes : ByteArray) : {α : Type} → Operation daemonPid α → Prop
  | _, .dispatch _ _ actual => actual = bytes

theorem machine_calls_supplied_frames (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × State daemonPid) (trace : List (Event (Operation daemonPid)))
    {α : Type} (operation : Operation daemonPid α)
    (invocation : (machine descriptor frames).Invokes initial trace operation) :
    ∃ bytes ∈ frames, operation.Frame bytes := by
  induction invocation with
  | here called =>
    simp only [machine] at called
    split at called
    · cases called
    · rename_i bytes present
      cases called with
      | here =>
        refine ⟨bytes, ?_, rfl⟩
        exact Array.mem_of_getElem? present
      | step continued => cases continued
  | next finished remaining ih => exact ih

def Operation.From (descriptor : Fd) (frames : Array ByteArray) :
    {α : Type} → Operation daemonPid α → Prop
  | _, .dispatch actual _ bytes => actual = descriptor ∧ bytes ∈ frames

theorem machine_dispatch_origin (descriptor : Fd) (frames : Array ByteArray)
    (initial : Nat × State daemonPid) (trace : List (Event (Operation daemonPid)))
    {α : Type} (operation : Operation daemonPid α)
    (invocation : (machine descriptor frames).Invokes initial trace operation) :
    operation.From descriptor frames := by
  induction invocation with
  | here called =>
    simp only [machine] at called
    split at called
    · cases called
    · rename_i bytes present
      cases called with
      | here => exact ⟨rfl, Array.mem_of_getElem? present⟩
      | step continued => cases continued
  | next finished remaining ih => exact ih

end Frames

namespace Receive

structure State (daemonPid : Pid) where
  control : ControlEffects.State daemonPid
  framer : Framer

inductive Outcome (daemonPid : Pid) where
  | consumed (state : State daemonPid)
  | eof (state : State daemonPid)
  | fatal (state : State daemonPid)

inductive Operation (daemonPid : Pid) : Type → Type where
  | read (descriptor : Fd) (count : UInt32) : Operation daemonPid (SysResult ByteArray)
  | frames (descriptor : Fd) (state : ControlEffects.State daemonPid) (frames : Array ByteArray) :
      Operation daemonPid
        {value // ∃ trace, (Frames.machine descriptor frames).Executes (0, state) trace value}
  | send (descriptor : Fd) (response : Response) :
      Operation daemonPid (CustodyEffects.Checked (SendEffects.program descriptor response))

def invoke : {α : Type} → Operation daemonPid α → IO α
  | _, .read descriptor count => Posix.read descriptor count
  | _, .frames descriptor state frames => Frames.run descriptor state frames 0
  | _, .send descriptor response =>
      (SendEffects.program descriptor response).interpret SendEffects.invoke

def fail (descriptor : Fd) (state : State daemonPid) (error : Errno) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  .call (.send descriptor (.error error.toNat)) fun _ => .done (.fatal state)

def program (descriptor : Fd) (state : State daemonPid) :
    Program (Operation daemonPid) (Outcome daemonPid) :=
  let remaining := controlBufferSize - state.framer.pendingSize
  if remaining == 0 then fail descriptor state Errno.messageTooLarge
  else .call (.read descriptor (UInt32.ofNat remaining)) fun received =>
    match received with
    | .error error => .done (if error == Errno.interrupted then .consumed state else .fatal state)
    | .ok bytes =>
        if bytes.isEmpty then .done (.eof state)
        else
          let fed := state.framer.feed bytes
          .call (.frames descriptor state.control fed.frames) fun returned =>
            match returned.val with
            | .fatal control => .done (.fatal ⟨control, fed.framer⟩)
            | .continue control =>
                let next := State.mk control fed.framer
                match fed.error with
                | none => .done (.consumed next)
                | some .frameTooLarge => fail descriptor next Errno.messageTooLarge
                | some .embeddedNul => fail descriptor next Errno.invalidArgument

def run (descriptor : Fd) (state : State daemonPid) :
    IO (CustodyEffects.Checked (program descriptor state)) :=
  (program descriptor state).interpret invoke

def Operation.Dispatches (descriptor : Fd) (frames : Array ByteArray) :
    {α : Type} → Operation daemonPid α → Prop
  | _, .frames actualDescriptor _ actualFrames => actualDescriptor = descriptor ∧ actualFrames = frames
  | _, _ => False

theorem dispatch_reads_exact (descriptor : Fd) (state : State daemonPid)
    (frames : Array ByteArray) (trace : List (Event (Operation daemonPid)))
    (invoked : InvokesWhere (Operation.Dispatches descriptor frames) (program descriptor state) trace) :
    ∃ bytes, bytes.isEmpty = false ∧ frames = (state.framer.feed bytes).frames ∧
      trace = [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩] := by
  unfold program at invoked
  dsimp only at invoked
  split at invoked
  · cases invoked with
    | here impossible => cases impossible
    | step remaining => cases remaining
  · cases invoked with
    | here impossible => cases impossible
    | step continued =>
      rename_i rest received
      dsimp only at continued
      cases received with
      | error error => cases continued
      | ok bytes =>
        dsimp only at continued
        by_cases empty : bytes.isEmpty = true
        · simp only [empty, ite_true] at continued
          cases continued
        · simp only [empty] at continued
          cases continued with
          | here exact =>
            exact ⟨bytes, Bool.eq_false_iff.mpr empty, exact.2.symm, rfl⟩
          | step afterFrames =>
            dsimp only at afterFrames
            split at afterFrames
            · cases afterFrames
            · split at afterFrames
              · cases afterFrames
              all_goals
                cases afterFrames with
                | here impossible => cases impossible
                | step remaining => cases remaining

theorem consumed_frames (descriptor : Fd) (state next : State daemonPid)
    (trace : List (Event (Operation daemonPid)))
    (execution : Executes (program descriptor state) trace (.consumed next)) :
    (next = state ∧ trace = [⟨_, .read descriptor
      (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .error Errno.interrupted⟩]) ∨
    ∃ (bytes : ByteArray)
      (handled : {value // ∃ trace, (Frames.machine descriptor (state.framer.feed bytes).frames).Executes
        (0, state.control) trace value}),
      bytes.isEmpty = false ∧ (state.framer.feed bytes).error = none ∧
      next.framer = (state.framer.feed bytes).framer ∧ handled.val = .continue next.control ∧
      trace = [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩,
        ⟨_, .frames descriptor state.control (state.framer.feed bytes).frames, handled⟩] := by
  unfold program at execution
  dsimp only at execution
  split at execution
  · cases execution with | call execution => cases execution
  · cases execution with
    | call execution =>
      rename_i rest received
      dsimp only at execution
      cases received with
      | error error =>
        dsimp only at execution
        split at execution
        · rename_i interrupted
          cases execution
          have same : error = Errno.interrupted := by simpa using interrupted
          cases same
          exact .inl ⟨rfl, rfl⟩
        · cases execution
      | ok bytes =>
        dsimp only at execution
        split at execution
        · cases execution
        · rename_i nonempty
          cases execution with
          | call execution =>
            rename_i rest handled
            dsimp only at execution
            split at execution
            · cases execution
            · rename_i control continued
              split at execution
              · rename_i valid
                cases execution
                exact .inr ⟨bytes, handled, Bool.eq_false_iff.mpr nonempty, valid, rfl, continued, rfl⟩
              all_goals cases execution with | call execution => cases execution

def Operation.DispatchesSource (descriptor : Fd) (state : ControlEffects.State daemonPid)
    (frames : Array ByteArray) : {α : Type} → Operation daemonPid α → Prop
  | _, .frames actual current bytes => actual = descriptor ∧ current = state ∧ bytes = frames
  | _, _ => False

theorem frames_invocation_source (descriptor actual : Fd) (state : State daemonPid)
    (current : ControlEffects.State daemonPid) (frames : Array ByteArray)
    (trace : List (Event (Operation daemonPid)))
    (invoked : InvokesWhere (Operation.DispatchesSource actual current frames)
      (program descriptor state) trace) :
    actual = descriptor ∧ current = state.control ∧
      ∃ bytes, bytes.isEmpty = false ∧ frames = (state.framer.feed bytes).frames ∧
        trace = [⟨_, .read descriptor (UInt32.ofNat (controlBufferSize - state.framer.pendingSize)), .ok bytes⟩] := by
  unfold program at invoked
  dsimp only at invoked
  split at invoked
  · cases invoked with
    | here impossible => cases impossible
    | step remaining => cases remaining
  · cases invoked with
    | here impossible => cases impossible
    | step continued =>
      rename_i rest received
      dsimp only at continued
      cases received with
      | error error => cases continued
      | ok bytes =>
        dsimp only at continued
        split at continued
        · cases continued
        · rename_i nonempty
          cases continued with
          | here source => exact ⟨source.1.symm, source.2.1.symm, bytes,
              Bool.eq_false_iff.mpr nonempty, source.2.2.symm, rfl⟩
          | step afterFrames =>
            dsimp only at afterFrames
            split at afterFrames
            · cases afterFrames
            · split at afterFrames
              · cases afterFrames
              all_goals
                cases afterFrames with
                | here impossible => cases impossible
                | step remaining => cases remaining

end Receive

end ProcessGuard.ControlEffects
