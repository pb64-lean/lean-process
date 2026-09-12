module

public import ProcessGuard.Posix
public import ProcessGuard.Protocol
public import Process.Effect

public section

/-! Shared bounded response framing and grammar for both ends of the control socket. -/

namespace Process.Guard.Client

open ProcessGuard ProcessGuard.Posix

/-- Maximum response payload, excluding the terminating newline. -/
def maxResponseBytes : Nat := 128

inductive ResponseError where
  | embeddedNul
  | invalidUtf8
  | oversized
  | unexpected (line : String)
  | closedByGuard
  | invalidReadCount
deriving BEq, DecidableEq, Repr

namespace ResponseError

def render : ResponseError → String
  | .embeddedNul => "process guard response contains an embedded NUL"
  | .invalidUtf8 => "process guard response is not valid UTF-8"
  | .oversized => "process guard returned an oversized response"
  | .unexpected line =>
      "unexpected process guard response: " ++ if line.isEmpty then "<empty>" else line
  | .closedByGuard => "process guard closed its control socket"
  | .invalidReadCount => "process guard read returned an invalid byte count"

instance : ToString ResponseError where
  toString := render

end ResponseError

/-- A response frame whose size bound is true by construction. -/
structure ResponseAccumulator where
  private mk ::
  bytes : ByteArray
  private bounded : bytes.size ≤ maxResponseBytes

instance : BEq ResponseAccumulator where
  beq left right := left.bytes == right.bytes

namespace ResponseAccumulator

def empty : ResponseAccumulator := .mk ByteArray.empty (by decide)

instance : EmptyCollection ResponseAccumulator := ⟨empty⟩

def size (accumulator : ResponseAccumulator) : Nat := accumulator.bytes.size

/-- Every constructible response accumulator remains inside the wire bound. -/
theorem size_le_max (accumulator : ResponseAccumulator) :
    accumulator.size ≤ maxResponseBytes := accumulator.bounded

def push (accumulator : ResponseAccumulator) (byte : UInt8) :
    Except ResponseError ResponseAccumulator :=
  if room : accumulator.bytes.size < maxResponseBytes then
    .ok (.mk (accumulator.bytes.push byte) (by
      simpa [ByteArray.size_push] using Nat.succ_le_of_lt room))
  else
    .error .oversized

theorem successful_push_increases_size
    (accumulator next : ResponseAccumulator) (byte : UInt8)
    (success : accumulator.push byte = .ok next) :
    next.size = accumulator.size + 1 := by
  unfold push at success
  split at success
  · simp only [Except.ok.injEq] at success
    cases success
    simp [size, ByteArray.size_push]
  · contradiction

end ResponseAccumulator

inductive Reply where
  | ok
  | registered (token : RegistrationToken)
  | release (alive : Bool)
  | rejected (error : Errno)
deriving BEq, DecidableEq, Repr

private def afterAsciiPrefix (line leading : String) : String :=
  String.ofList (line.toList.drop leading.length)

private def isAsciiDigit (character : Char) : Bool :=
  let value := character.toNat
  48 ≤ value && value ≤ 57

private def isNonzeroAsciiDigit (character : Char) : Bool :=
  let value := character.toNat
  49 ≤ value && value ≤ 57

/-- Parse `ERROR` followed by a positive decimal errno within signed-int range. -/
private def parseErrorNumber (text : String) : Option Errno := do
  let first :: rest := text.toList | none
  guard (isNonzeroAsciiDigit first && rest.all isAsciiDigit)
  let value ← text.toNat?
  guard (value ≤ ProcessGuard.intMax)
  pure (UInt32.ofNat value)

/-- Parse a complete response after framing removed LF and one optional final CR. -/
def parseResponseLine (bytes : ByteArray) : Except ResponseError Reply := do
  if bytes.findIdx? (· = 0) |>.isSome then
    .error .embeddedNul
  else
    let line ← match String.fromUTF8? bytes with
      | some line => pure line
      | none => .error .invalidUtf8
    if line = "OK" then
      pure .ok
    else if line.startsWith "OK REGISTERED " then
      match ProcessGuard.parseRegistrationToken
          (afterAsciiPrefix line "OK REGISTERED ") with
      | .ok token => pure (.registered token)
      | .error _ => .error (.unexpected line)
    else if line = "OK 0" then
      pure (.release false)
    else if line = "OK 1" then
      pure (.release true)
    else if line.startsWith "ERROR " then
      match parseErrorNumber (afterAsciiPrefix line "ERROR ") with
      | some error => pure (.rejected error)
      | none => .error (.unexpected line)
    else
      .error (.unexpected line)

inductive FeedResult where
  | pending (accumulator : ResponseAccumulator)
  | complete (reply : Reply)
  | failed (error : ResponseError)
deriving BEq

namespace ResponseAccumulator

private def withoutOptionalFinalCarriageReturn (bytes : ByteArray) : ByteArray :=
  match bytes.data.back? with
  | some 13 => bytes.extract 0 (bytes.size - 1)
  | _ => bytes

/--
Consume one wire byte. A single CR immediately before LF is accepted as CRLF
framing; interior CR bytes remain part of the response and fail the grammar.
Every byte still consumes bounded capacity, LF terminates the frame, and NUL is
always fatal.
-/
def feedByte (accumulator : ResponseAccumulator) (byte : UInt8) : FeedResult :=
  if byte = 0 then
    .failed .embeddedNul
  else if byte = 10 then
    match parseResponseLine (withoutOptionalFinalCarriageReturn accumulator.bytes) with
    | .ok reply => .complete reply
    | .error error => .failed error
  else
    match accumulator.push byte with
    | .ok next => .pending next
    | .error error => .failed error

@[expose] def parse (accumulator : ResponseAccumulator) (remaining : List UInt8) :
    Except ResponseError Reply :=
    match remaining with
    | [] => .error .closedByGuard
    | byte :: rest =>
        match accumulator.feedByte byte with
        | .pending next => parse next rest
        | .failed error => .error error
        | .complete reply =>
            if rest.isEmpty then .ok reply
            else .error (.unexpected "<trailing bytes>")

/-- A successful response consumes its entire frame; a proper prefix cannot also succeed. -/
theorem parse_success_prefix (accumulator : ResponseAccumulator)
    (first rest : List UInt8) (reply other : Reply)
    (prefixParsed : accumulator.parse first = .ok reply)
    (wholeParsed : accumulator.parse (first ++ rest) = .ok other) :
    rest = [] ∧ reply = other := by
  induction first generalizing accumulator with
  | nil => simp [parse] at prefixParsed
  | cons byte first ih =>
      simp only [parse, List.cons_append] at prefixParsed wholeParsed
      cases fed : accumulator.feedByte byte with
      | pending next =>
          simp only [fed] at prefixParsed wholeParsed
          exact ih next prefixParsed wholeParsed
      | failed error => simp only [fed] at prefixParsed; cases prefixParsed
      | complete actual =>
          simp only [fed] at prefixParsed wholeParsed
          cases first with
          | cons head tail => simp at prefixParsed
          | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte, Except.ok.injEq,
                List.nil_append] at prefixParsed wholeParsed
              cases rest with
              | nil => simp only [List.isEmpty_nil, ↓reduceIte, Except.ok.injEq] at wholeParsed
                       exact ⟨rfl, prefixParsed.symm.trans wholeParsed⟩
              | cons head tail => simp at wholeParsed

end ResponseAccumulator

/-- Pure helper for a complete, exactly-one-response byte stream. -/
@[expose] def parseResponseBytes (bytes : ByteArray) : Except ResponseError Reply :=
  ResponseAccumulator.empty.parse bytes.toList

end Process.Guard.Client

namespace ProcessGuard.Response

def reply : Response → Process.Guard.Client.Reply
  | .ok => .ok
  | .registered token => .registered token
  | .release alive => .release alive
  | .error number => .rejected (UInt32.ofNat number)

abbrev Encoding (response : Response) :=
  { bytes : ByteArray // bytes = response.encode ∧
    Process.Guard.Client.parseResponseBytes bytes = .ok response.reply }

/-- Supervisor output is checked against the very decoder used by the client. -/
def checkedEncoding (response : Response) : Option (Encoding response) :=
  match parsed : Process.Guard.Client.parseResponseBytes response.encode with
  | .error _ => none
  | .ok actual =>
      if same : actual = response.reply then
        some ⟨response.encode, rfl, by simpa only [same] using parsed⟩
      else none

end ProcessGuard.Response

namespace ProcessGuard.SendEffects

open Process.Effect Posix

inductive Operation : Type → Type where
  | write (descriptor : Fd) (bytes : ByteArray) : Operation (SysResult Unit)

def invoke : {α : Type} → Operation α → IO α
  | _, .write descriptor bytes => Posix.writeAll descriptor bytes

def program (descriptor : Fd) (response : Response) : Program Operation Bool :=
  match response.checkedEncoding with
  | none => .done false
  | some encoding => .call (.write descriptor encoding.val) fun result =>
      .done (match result with | .ok () => true | .error _ => false)

def Operation.Writes (descriptor : Fd) (bytes : ByteArray) :
    {α : Type} → Operation α → Prop
  | _, .write actualDescriptor actualBytes =>
      actualDescriptor = descriptor ∧ actualBytes = bytes

/-- The first byte may arrive before writeAll returns; the attempted write is already checked. -/
theorem write_has_encoding (descriptor : Fd) (response : Response) (bytes : ByteArray)
    (trace : List (Event Operation))
    (invocation : InvokesWhere (Operation.Writes descriptor bytes)
      (program descriptor response) trace) :
    ∃ encoding : Response.Encoding response, bytes = encoding.val ∧ trace = [] := by
  unfold program at invocation
  split at invocation
  · cases invocation
  · rename_i encoding _
    cases invocation with
    | here same => exact ⟨encoding, same.2.symm, rfl⟩
    | step remaining => cases remaining

theorem success_encoded (descriptor : Fd) (response : Response) (trace : List (Event Operation))
    (execution : Executes (program descriptor response) trace true) :
    ∃ encoding : Response.Encoding response,
      trace = [⟨_, .write descriptor encoding.val, .ok ()⟩] := by
  unfold program at execution
  split at execution
  · cases execution
  · rename_i encoding _
    cases execution with
    | call execution =>
      rename_i tail result
      cases result with
      | error error => cases execution
      | ok value =>
        cases value
        cases execution
        exact ⟨encoding, rfl⟩

end ProcessGuard.SendEffects
