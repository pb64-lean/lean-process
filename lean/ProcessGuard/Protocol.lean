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
deriving BEq, Repr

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
  feedBytes bytes.toList framer.pending #[]

end Framer

end ProcessGuard
