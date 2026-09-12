module

public import ProcessGuard.Options

public section

/-! Pure control-protocol parsing, rendering, and incremental line framing. -/

namespace ProcessGuard

inductive Request where
  | ping
  | register (processGroup : ProcessGroupId)
  | confirm (token : RegistrationToken)
  | abort (token : RegistrationToken)
  | signal (token : RegistrationToken) (signal : ManagedSignal)
  | release (token : RegistrationToken)
deriving BEq, DecidableEq, Repr

namespace Request

def render : Request → String
  | .ping => "PING"
  | .register processGroup => "REGISTER " ++ toString processGroup
  | .confirm token => "CONFIRM " ++ toString token
  | .abort token => "ABORT " ++ toString token
  | .signal token kind =>
      "SIGNAL " ++ toString token ++ " " ++ toString kind
  | .release token => "RELEASE " ++ toString token

def encode (request : Request) : ByteArray :=
  (request.render ++ "\n").toUTF8

instance : ToString Request where
  toString := render

end Request

inductive Response where
  | ok
  | registered (token : RegistrationToken)
  /-- `true` means the exact group remains live; `false` means RELEASE removed it. -/
  | release (alive : Bool)
  | error (errorNumber : Nat)
deriving BEq, Repr

namespace Response

def render : Response → String
  | .ok => "OK\n"
  | .registered token => "OK REGISTERED " ++ toString token ++ "\n"
  | .release false => "OK 0\n"
  | .release true => "OK 1\n"
  | .error errorNumber => "ERROR " ++ toString errorNumber ++ "\n"

def encode (response : Response) : ByteArray := response.render.toUTF8

instance : ToString Response where
  toString := render

end Response

inductive ProtocolError where
  | embeddedNul
  | invalidUtf8
  | invalidRequest
  | invalidProcessGroup
deriving BEq, DecidableEq, Repr

namespace ProtocolError

def render : ProtocolError → String
  | .embeddedNul => "control request contains an embedded NUL"
  | .invalidUtf8 => "control request is not valid UTF-8"
  | .invalidRequest => "invalid control request"
  | .invalidProcessGroup => "invalid process-group identifier"

instance : ToString ProtocolError where
  toString := render

end ProtocolError

def parseProcessGroupId (text : String) : Except ProtocolError ProcessGroupId := do
  let value ← match parseBoundedNat text 2 intMax with
    | some value => pure value
    | none => .error .invalidProcessGroup
  match ProcessGroupId.ofNat? value with
  | some processGroup => pure processGroup
  | none => .error .invalidProcessGroup

def parseRegistrationToken (text : String) : Except ProtocolError RegistrationToken := do
  let bytes := text.toUTF8
  let canonicalDecimal :=
    !bytes.isEmpty && bytes[0]? != some 48 &&
      bytes.data.all fun byte => 48 ≤ byte.toNat && byte.toNat ≤ 57
  if !canonicalDecimal then
    .error .invalidRequest
  let value ← match parseBoundedNat text 1 intMax with
    | some value => pure value
    | none => .error .invalidRequest
  match RegistrationToken.ofNat? value with
  | some token => pure token
  | none => .error .invalidRequest

private def containsNul (line : String) : Bool :=
  line.toList.any (· = Char.ofNat 0)

private def afterAsciiPrefix (line leading : String) : String :=
  String.ofList (line.toList.drop leading.length)

/-- Parse one line after framing has removed LF and an optional preceding CR. -/
def parseRequest (line : String) : Except ProtocolError Request := do
  if containsNul line then
    .error .embeddedNul
  else if line = "PING" then
    pure .ping
  else if line.startsWith "REGISTER " then
    pure (.register (← parseProcessGroupId (afterAsciiPrefix line "REGISTER ")))
  else if line.startsWith "CONFIRM " then
    pure (.confirm (← parseRegistrationToken (afterAsciiPrefix line "CONFIRM ")))
  else if line.startsWith "ABORT " then
    pure (.abort (← parseRegistrationToken (afterAsciiPrefix line "ABORT ")))
  else if line.startsWith "SIGNAL " then
    match (afterAsciiPrefix line "SIGNAL ").splitOn " " with
    | [tokenText, signalText] =>
        let token ← parseRegistrationToken tokenText
        match signalText with
        | "TERM" => pure (.signal token .term)
        | "KILL" => pure (.signal token .kill)
        | _ => .error .invalidRequest
    | _ => .error .invalidRequest
  else if line.startsWith "RELEASE " then
    pure (.release (← parseRegistrationToken (afterAsciiPrefix line "RELEASE ")))
  else
    .error .invalidRequest

def parseRequestBytes (line : ByteArray) : Except ProtocolError Request := do
  if line.findIdx? (· = 0) |>.isSome then
    .error .embeddedNul
  else
    match String.fromUTF8? line with
    | some text => parseRequest text
    | none => .error .invalidUtf8

inductive FramingError where
  | embeddedNul
  | frameTooLarge
deriving BEq, DecidableEq, Repr

namespace FramingError

def render : FramingError → String
  | .embeddedNul => "control stream contains an embedded NUL"
  | .frameTooLarge => "control request exceeds the 4096-byte buffer"

instance : ToString FramingError where
  toString := render

end FramingError

/-- Incremental state for newline-delimited control requests. -/
structure Framer where
  private mk ::
  pending : ByteArray
deriving BEq

namespace Framer

def empty : Framer := .mk ByteArray.empty

theorem eq_empty_of_pending_empty (framer : Framer) (emptyPending : framer.pending.isEmpty = true) :
    framer = empty := by
  rcases framer with ⟨pending⟩
  have zero : pending.size = 0 := by simpa [ByteArray.isEmpty] using emptyPending
  have noBytes := ByteArray.size_eq_zero_iff.mp zero
  cases noBytes
  rfl

instance : EmptyCollection Framer := ⟨empty⟩

def pendingSize (framer : Framer) : Nat := framer.pending.size

structure FeedResult where
  framer : Framer
  frames : Array ByteArray
  /-- A fatal error encountered after every frame in `frames` was completed. -/
  error : Option FramingError := none
deriving BEq

private def withoutOptionalCarriageReturn (bytes : ByteArray) : ByteArray :=
  match bytes.data.back? with
  | some 13 => bytes.extract 0 (bytes.size - 1)
  | _ => bytes

private def feedBytes
    (bytes : List UInt8) (pending : ByteArray) (frames : Array ByteArray) :
    FeedResult :=
  match bytes with
  | [] => { framer := .mk pending, frames }
  | byte :: rest =>
      if byte = 0 then
        { framer := .mk pending, frames, error := some .embeddedNul }
      else if byte = 10 then
        let frame := withoutOptionalCarriageReturn pending
        feedBytes rest ByteArray.empty (frames.push frame)
      else if controlBufferSize ≤ pending.size + 1 then
        { framer := .mk pending, frames, error := some .frameTooLarge }
      else
        feedBytes rest (pending.push byte) frames

private theorem feedBytes_append (left right : List UInt8) (pending : ByteArray)
    (frames : Array ByteArray) :
    feedBytes (left ++ right) pending frames =
      let first := feedBytes left pending frames
      match first.error with
      | some _ => first
      | none => feedBytes right first.framer.pending first.frames := by
  induction left generalizing pending frames with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.cons_append, feedBytes]
      split
      · rfl
      · split
        · exact ih _ _
        · split
          · rfl
          · exact ih _ _

private theorem feedBytes_frames (bytes : List UInt8) (pending : ByteArray)
    (frames : Array ByteArray) :
    feedBytes bytes pending frames =
      let next := feedBytes bytes pending #[]
      { next with frames := frames ++ next.frames } := by
  induction bytes generalizing pending frames with
  | nil => simp [feedBytes]
  | cons byte rest ih =>
      simp only [feedBytes]
      split
      · simp
      · split
        · rw [ih, ih (frames := #[].push (withoutOptionalCarriageReturn pending))]
          simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
        · split
          · simp
          · exact ih _ _

/--
Consume any number of complete frames and retain a fragmented final frame.

The 4096-byte limit includes the newline: at most 4095 non-newline bytes may
be pending.
Overflow and embedded NUL are fatal framing errors. `FeedResult` nevertheless
retains every frame completed before the offending byte so callers can apply
their protocol effects and responses in stream order before failing closed.
Those frames may still fail `parseRequestBytes` independently.
-/
def feed (framer : Framer) (bytes : ByteArray) : FeedResult :=
  feedBytes bytes.data.toList framer.pending #[]

/-- Arbitrary native read fragmentation preserves framing and completed-frame order. -/
theorem feed_append (framer : Framer) (left right : ByteArray)
    (valid : (framer.feed left).error = none) :
    framer.feed (left ++ right) =
      let first := framer.feed left
      let second := first.framer.feed right
      { second with frames := first.frames ++ second.frames } := by
  simp only [feed, ByteArray.data_append, Array.toList_append, feedBytes_append]
  change (match (framer.feed left).error with
    | some _ => framer.feed left
    | none => feedBytes right.data.toList (framer.feed left).framer.pending (framer.feed left).frames) = _
  rw [valid]
  exact feedBytes_frames _ _ _

theorem feed_prefix_valid (framer : Framer) (left right : ByteArray)
    (valid : (framer.feed (left ++ right)).error = none) :
    (framer.feed left).error = none := by
  simp only [feed, ByteArray.data_append, Array.toList_append, feedBytes_append] at valid
  split at valid
  · rename_i error failed
    rw [failed] at valid
    cases valid
  · assumption

private theorem feedBytes_empty_output (bytes : List UInt8) (pending : ByteArray)
    (valid : (feedBytes bytes pending #[]).error = none)
    (frames : (feedBytes bytes pending #[]).frames = #[])
    (empty : (feedBytes bytes pending #[]).framer.pending.isEmpty = true) :
    bytes = [] ∧ pending.isEmpty = true := by
  induction bytes generalizing pending with
  | nil => exact ⟨rfl, empty⟩
  | cons byte rest ih =>
    simp only [feedBytes] at valid frames empty
    by_cases nul : byte = 0
    · simp only [nul, ite_true] at valid
      cases valid
    · simp only [nul, ite_false] at valid frames empty
      by_cases newline : byte = 10
      · have framed := congrArg FeedResult.frames
          (feedBytes_frames rest ByteArray.empty (#[].push (withoutOptionalCarriageReturn pending)))
        simp only [newline, ite_true] at frames
        rw [frames] at framed
        simp at framed
      · simp only [newline, ite_false] at valid frames empty
        by_cases large : controlBufferSize ≤ pending.size + 1
        · simp only [large, ite_true] at valid
          cases valid
        · simp only [large, ite_false] at valid frames empty
          obtain ⟨_, impossible⟩ := ih _ valid frames empty
          simp [ByteArray.isEmpty, ByteArray.size_push] at impossible

theorem feed_empty_output (framer : Framer) (bytes : ByteArray)
    (valid : (framer.feed bytes).error = none)
    (frames : (framer.feed bytes).frames = #[])
    (empty : (framer.feed bytes).framer.pending.isEmpty = true) :
    bytes.isEmpty = true ∧ framer.pending.isEmpty = true := by
  obtain ⟨noBytes, noPending⟩ := feedBytes_empty_output bytes.data.toList framer.pending valid frames empty
  refine ⟨?_, noPending⟩
  have noData : bytes.data = #[] := by simpa using noBytes
  simp [ByteArray.isEmpty, ByteArray.size, noData]

/-- A sequence of the production `feed` transitions under arbitrary read boundaries. -/
inductive Delivered (initial : Framer) : ByteArray → Framer → Array ByteArray → Prop where
  | empty : Delivered initial ByteArray.empty initial #[]
  | chunk (bytes : ByteArray) (state : Framer) (frames : Array ByteArray)
      (nextBytes : ByteArray) : Delivered initial bytes state frames →
      (state.feed nextBytes).error = none →
      Delivered initial (bytes ++ nextBytes) (state.feed nextBytes).framer
        (frames ++ (state.feed nextBytes).frames)

/-- Incremental execution is exactly batch framing of the delivered byte stream. -/
theorem delivered_exact (delivery : Delivered initial bytes state frames) :
    initial.feed bytes = ⟨state, frames, none⟩ := by
  induction delivery with
  | empty => rfl
  | chunk bytes state frames nextBytes previous valid ih =>
      rw [feed_append _ _ _ (by rw [ih]), ih]
      simp only
      rw [valid]

end Framer

namespace Request

/-- A check of the actual framed wire bytes, not a premise about decimal rendering. -/
structure Encoding (request : Request) where
  frame : ByteArray
  frames : (Framer.empty.feed request.encode).frames = #[frame]
  pending : (Framer.empty.feed request.encode).framer.pending.isEmpty = true
  framing : (Framer.empty.feed request.encode).error = none
  parsed : parseRequestBytes frame = .ok request

def checkedEncoding (request : Request) : Option (Encoding request) := do
  let fed := Framer.empty.feed request.encode
  let frame ← fed.frames[0]?
  if frames : fed.frames = #[frame] then
    if pending : fed.framer.pending.isEmpty = true then
      if framing : fed.error = none then
        match parsed : parseRequestBytes frame with
        | .error _ => none
        | .ok actual =>
            if same : actual = request then
              some ⟨frame, frames, pending, framing, by simpa only [same] using parsed⟩
            else none
      else none
    else none
  else none

end Request

end ProcessGuard
