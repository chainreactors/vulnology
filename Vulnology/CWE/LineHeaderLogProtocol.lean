import Vulnology.CWE.CWE93CrlfNeutralization
import Vulnology.CWE.CWE113HttpHeaderNeutralization
import Vulnology.CWE.CWE117LogNeutralization
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime

/-! A finite explicit protocol for semantic examples, not HTTP/XML/log text
parsing. The decoder is real but deliberately recognizes only raw octets and
selected percent escapes. `SyntaxToken.literal` is an approved literal-token
interpretation, not a proof of a production byte-escaping algorithm. -/
namespace CWE.LineHeaderLogProtocol

inductive Encoding where
  | rawOctets | selectedPercent | unknown | unsupported (codec : Nat)
  deriving DecidableEq

inductive Failure where
  | unknownEncoding | unsupportedEncoding | malformedEscape | invalidOctet
  | unknownFormat | writerFailure
  deriving DecidableEq

inductive Format where
  | crlfRecords | lfRecords | semicolonFields | headerHT | literalData
  | literalLFThenSemicolon
  deriving DecidableEq

inductive Neutralizer where
  | raw | literal | literalFirst
  deriving DecidableEq

inductive Externality where
  | external | internal
  deriving DecidableEq

inductive Target where
  | header (direction : HTTPHeaderDirection)
  | log (id : Nat)
  | display | constructOnly
  deriving DecidableEq

inductive Writing where
  | commit | failBeforeCommit | failAfterCommit
  deriving DecidableEq

structure Input where
  occurrence : Nat
  bytes : List Nat
  encoding : Encoding
  format : Option Format
  neutralizer : Neutralizer
  origin : Externality
  httpAgent : Option Nat
  target : Target
  writing : Writing
  deriving DecidableEq

structure Decoded where
  value : Nat
  start : Nat
  length : Nat
  deriving DecidableEq

structure Emitted where
  token : SyntaxToken Nat
  origin : Option (Nat × Nat)
  deriving DecidableEq

structure Wire where
  format : Format
  data : List Emitted
  deriving DecidableEq

structure Log where
  id : Nat
  format : Format
  deriving DecidableEq

inductive Event where
  | headerIncluded (occurrence : Nat) (direction : HTTPHeaderDirection) (wire : Wire)
  | logWritten (occurrence : Nat) (log : Log) (wire : Wire)
  | displayed (occurrence : Nat) (wire : Wire)
  | failed (reason : Failure)
  deriving DecidableEq

structure Evaluation where
  output : Option Wire
  events : List Event
  error : Option Failure
  deriving DecidableEq

def decodeRawFrom (offset : Nat) : List Nat → Except Failure (List Decoded)
  | [] => .ok []
  | value :: rest => do
      if value < 256 then
        let suffix ← decodeRawFrom (offset + 1) rest
        pure (⟨value,offset,1⟩ :: suffix)
      else throw .invalidOctet

/-- Only these explicitly named escapes are supported. Unknown escapes remain
errors; there is no assumed codec, truncation or conversion to an empty value. -/
def decodePercentFrom (offset : Nat) : List Nat → Except Failure (List Decoded)
  | [] => .ok []
  | 37 :: 48 :: 100 :: rest => do
      let suffix ← decodePercentFrom (offset + 3) rest
      pure (⟨13,offset,3⟩ :: suffix)
  | 37 :: 48 :: 97 :: rest => do
      let suffix ← decodePercentFrom (offset + 3) rest
      pure (⟨10,offset,3⟩ :: suffix)
  | 37 :: 48 :: 57 :: rest => do
      let suffix ← decodePercentFrom (offset + 3) rest
      pure (⟨9,offset,3⟩ :: suffix)
  | 37 :: 50 :: 48 :: rest => do
      let suffix ← decodePercentFrom (offset + 3) rest
      pure (⟨32,offset,3⟩ :: suffix)
  | 37 :: 51 :: 98 :: rest => do
      let suffix ← decodePercentFrom (offset + 3) rest
      pure (⟨59,offset,3⟩ :: suffix)
  | 37 :: _ => .error .malformedEscape
  | value :: rest => do
      if value < 256 then
        let suffix ← decodePercentFrom (offset + 1) rest
        pure (⟨value,offset,1⟩ :: suffix)
      else throw .invalidOctet

def decode (encoding : Encoding) (bytes : List Nat) : Except Failure (List Decoded) :=
  match encoding with
  | .unknown => .error .unknownEncoding
  | .unsupported _ => .error .unsupportedEncoding
  | .rawOctets => decodeRawFrom 0 bytes
  | .selectedPercent => decodePercentFrom 0 bytes

def emit (neutralizer : Neutralizer) (index : Nat) (value : Decoded) : Emitted :=
  let token := match neutralizer with
    | .raw => SyntaxToken.syntax value.value
    | .literal => SyntaxToken.literal value.value
    | .literalFirst => if index = 0 then SyntaxToken.literal value.value else SyntaxToken.syntax value.value
  ⟨token,some (value.start,value.length)⟩

def render (neutralizer : Neutralizer) (values : List Decoded) : List Emitted :=
  values.zipIdx.map fun row => emit neutralizer row.2 row.1

/-- A known finite header-continuation context includes trusted CRLF before
the input contribution. Template tokens have no input origin. Leading HT/SP
is a continuation control here; interior ordinary OWS remains data. -/
def assemble (format : Format) (data : List Emitted) : Wire :=
  match format with
  | .headerHT => ⟨format,[⟨.syntax 13,none⟩,⟨.syntax 10,none⟩] ++ data⟩
  | .crlfRecords | .lfRecords | .semicolonFields | .literalData | .literalLFThenSemicolon =>
      ⟨format,data⟩

def failed (reason : Failure) : Evaluation := ⟨none,[.failed reason],some reason⟩

/-- One original decoding/encoding result is retained even when the log writer
fails. A failed-after-commit write remains an actual write; a fail-before-commit
attempt creates no written event. Headers require inclusion, not transport. -/
def evaluate (input : Input) : Evaluation :=
  match decode input.encoding input.bytes with
  | .error reason => failed reason
  | .ok decoded =>
      match CheckedInput.require Failure.unknownFormat input.format with
      | .error reason => failed reason
      | .ok format =>
          let wire := assemble format (render input.neutralizer decoded)
          match input.target with
          | .header direction => ⟨some wire,[.headerIncluded input.occurrence direction wire],none⟩
          | .display => ⟨some wire,[.displayed input.occurrence wire],none⟩
          | .constructOnly => ⟨some wire,[],none⟩
          | .log id =>
              let log : Log := ⟨id,format⟩
              match input.writing with
              | .commit => ⟨some wire,[.logWritten input.occurrence log wire],none⟩
              | .failBeforeCommit => ⟨some wire,[.failed .writerFailure],some .writerFailure⟩
              | .failAfterCommit =>
                  ⟨some wire,[.logWritten input.occurrence log wire,.failed .writerFailure],some .writerFailure⟩

def wireTokens (wire : Wire) : List (SyntaxToken Nat) := wire.data.map Emitted.token

def tokens (wire : Wire) : List Nat := (wireTokens wire).map SyntaxToken.value

def specialPattern (format : Format) (role : BoundaryRole) (values : List Nat) : Prop :=
  match format with
  | .crlfRecords => role = .line ∧ values = [13,10]
  | .lfRecords => role = .line ∧ values = [10]
  | .semicolonFields => role = .parameter ∧ values = [59]
  | .headerHT => role = .value ∧ (values = [9] ∨ values = [32])
  | .literalLFThenSemicolon => role = .parameter ∧ values = [10,59]
  | .literalData => False

inductive ContinuationMarker where
  | tab | space
  deriving DecidableEq

def ContinuationMarker.code : ContinuationMarker → Nat
  | .tab => 9
  | .space => 32

inductive HeaderField where
  | ordinary (payload : List Nat)
  | continued (marker : ContinuationMarker) (payload : List Nat)
  deriving DecidableEq

/-- Interpret the explicitly framed finite continuation context once. Leading
HT/SP activates continuation, interior OWS remains ordinary data, and malformed
framing has no interpretation. Both active-span and meaning use this parser. -/
def parseHeader : List (SyntaxToken Nat) → Option HeaderField
  | .syntax 13 :: .syntax 10 :: .syntax 9 :: rest =>
      some (.continued .tab (rest.map SyntaxToken.value))
  | .syntax 13 :: .syntax 10 :: .syntax 32 :: rest =>
      some (.continued .space (rest.map SyntaxToken.value))
  | .syntax 13 :: .syntax 10 :: rest => some (.ordinary (rest.map SyntaxToken.value))
  | _ => none

def active (wire : Wire) (use : BoundaryUse) : Prop :=
  let span := ((wireTokens wire).drop use.start).take use.length
  match wire.format with
  | .crlfRecords => use.role = .line ∧ span = [.syntax 13,.syntax 10]
  | .lfRecords => use.role = .line ∧ span = [.syntax 10]
  | .semicolonFields => use.role = .parameter ∧ span = [.syntax 59]
  | .headerHT =>
      match parseHeader (wireTokens wire) with
      | some (.continued marker _) =>
          use.role = .value ∧ use.start = 2 ∧ use.length = 1 ∧ span = [.syntax marker.code]
      | some (.ordinary _) | none => False
  | .literalLFThenSemicolon => use.role = .parameter ∧ span = [.literal 10,.syntax 59]
  | .literalData => False

instance activeDecidable (wire : Wire) (use : BoundaryUse) : Decidable (active wire use) := by
  unfold active
  cases wire.format <;> try infer_instance
  cases parseHeader (wireTokens wire) with
  | none => infer_instance
  | some field => cases field <;> infer_instance

def requires (input : Input) (start length : Nat) (role : BoundaryRole) : Prop :=
  match input.format,decode input.encoding ((input.bytes.drop start).take length) with
  | some .headerHT,.ok decoded => start = 0 ∧ specialPattern .headerHT role (decoded.map Decoded.value)
  | some format,.ok decoded => specialPattern format role (decoded.map Decoded.value)
  | _,_ => False

/-- The first/last provenance intervals identify the exact contiguous source
span of this actual emitted contribution. Production encoders with reordering
or discontinuous origins require their own admitted origin relation. -/
def sourceSpan (wire : Wire) (use : BoundaryUse) : Option (Nat × Nat) := do
  let first ← wire.data[use.start]?
  let last ← wire.data[use.start + use.length - 1]?
  let firstOrigin ← first.origin
  let lastOrigin ← last.origin
  pure (firstOrigin.1,lastOrigin.1 + lastOrigin.2 - firstOrigin.1)

def boundaryShape : Format → Option (BoundaryRole × Nat)
  | .crlfRecords => some (.line,2)
  | .lfRecords => some (.line,1)
  | .semicolonFields => some (.parameter,1)
  | .headerHT => some (.value,1)
  | .literalLFThenSemicolon => some (.parameter,2)
  | .literalData => none

def boundaries (wire : Wire) : List BoundaryUse :=
  match boundaryShape wire.format with
  | none => []
  | some (role,length) =>
      (List.range wire.data.length).filterMap fun offset =>
        let use : BoundaryUse := ⟨role,offset,length⟩
        if active wire use then some use else none

def prepend (value : Nat) : List (List Nat) → List (List Nat)
  | [] => [[value]]
  | first :: rest => (value :: first) :: rest

def splitSingle (separator : Nat) : List (SyntaxToken Nat) → List (List Nat)
  | [] => [[]]
  | .syntax value :: rest =>
      if value = separator then [] :: splitSingle separator rest
      else prepend value (splitSingle separator rest)
  | .literal value :: rest => prepend value (splitSingle separator rest)

def splitCRLF : List (SyntaxToken Nat) → List (List Nat)
  | [] => [[]]
  | .syntax 13 :: .syntax 10 :: rest => [] :: splitCRLF rest
  | token :: rest => prepend token.value (splitCRLF rest)

def splitLiteralLFThenSemicolon : List (SyntaxToken Nat) → List (List Nat)
  | [] => [[]]
  | .literal 10 :: .syntax 59 :: rest => prepend 10 ([] :: splitLiteralLFThenSemicolon rest)
  | token :: rest => prepend token.value (splitLiteralLFThenSemicolon rest)

def meaning (wire : Wire) : Option (List (List Nat)) :=
  match wire.format with
  | .crlfRecords => some (splitCRLF (wireTokens wire))
  | .lfRecords => some (splitSingle 10 (wireTokens wire))
  | .semicolonFields => some (splitSingle 59 (wireTokens wire))
  | .headerHT =>
      (parseHeader (wireTokens wire)).map fun field => match field with
        | .ordinary payload => [payload]
        | .continued _ payload => [payload]
  | .literalLFThenSemicolon => some (splitLiteralLFThenSemicolon (wireTokens wire))
  | .literalData => some [tokens wire]

def intended (input : Input) (outcome : Option (List (List Nat))) : Prop :=
  match decode input.encoding input.bytes with
  | .error _ => outcome = none
  | .ok decoded => outcome = some [decoded.map Decoded.value]

def boundaryModel : SyntaxBoundaries Input Wire (List (List Nat)) Nat where
  elements := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => (evaluate input).output = some wire
      interpret := fun wire outcome => outcome = meaning wire
      acceptable := fun input result => intended input (some result) }
    received := fun _ => True
    externallyInfluenced := fun input => input.origin = .external
    constructed := fun input => (evaluate input).output.isSome = true
    special := fun _ wire => boundaries wire ≠ []
    intended := intended }
  source := Input.bytes
  tokens := tokens
  parse := fun wire => ⟨meaning wire,boundaries wire⟩
  requiresNeutralization := requires
  originates := fun _ start length wire use => sourceSpan wire use = some (start,length)

def residualUse : SpecialElementUse Input Wire (List (List Nat)) Nat :=
  ⟨boundaryModel,fun _ wire use => active wire use⟩

/-- `crlfUses` selects the CR/LF-active grammar, excluding a literal LF in a
larger span whose only active special element is an unrelated semicolon. -/
def crlf : CRLFNeutralization Input Wire (List (List Nat)) Nat where
  use := residualUse
  carriageReturn := 13
  lineFeed := 10
  crlfUses := fun _ wire use =>
    (wire.format = .crlfRecords ∨ wire.format = .lfRecords) ∧ active wire use

def http : HTTPHeaderNeutralization Input Wire (List (List Nat)) Nat Nat where
  use := residualUse
  fromAgent := fun input start length agent =>
    input.httpAgent = some agent ∧ 0 < length ∧ start + length ≤ input.bytes.length
  includedInHeaders := fun input wire use direction =>
    .headerIncluded input.occurrence direction wire ∈ (evaluate input).events ∧
      use.Valid wire.data.length
  headerUses := fun _ wire use _ =>
    (wire.format = .crlfRecords ∨ wire.format = .lfRecords ∨ wire.format = .headerHT) ∧ active wire use

def logging : LogNeutralization Input Wire (List (List Nat)) Nat Log where
  use := residualUse
  fromExternal := fun input start length =>
    input.origin = .external ∧ 0 < length ∧ start + length ≤ input.bytes.length
  written := fun input wire log => .logWritten input.occurrence log wire ∈ (evaluate input).events
  formatUses := fun log wire use => log.format = wire.format ∧ active wire use

inductive EventSummary where
  | header (direction : HTTPHeaderDirection)
  | logWrite | displayed | failure (reason : Failure)
  deriving DecidableEq

structure Summary where
  error : Option Failure
  events : List EventSummary
  deriving DecidableEq

def summarize (evaluation : Evaluation) : Summary :=
  ⟨evaluation.error,evaluation.events.map fun event => match event with
    | .headerIncluded _ direction _ => .header direction
    | .logWritten _ _ _ => .logWrite
    | .displayed _ _ => .displayed
    | .failed reason => .failure reason⟩

abbrev Audit := AuditedEvaluation.Audit Summary

def perform (input : Input) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize input.occurrence (evaluate input) history

theorem complete_result_and_audit (input : Input) (history : List Audit) :
    (perform input history).1 = evaluate input ∧
    (perform input history).2 = history ++ [⟨input.occurrence,summarize (evaluate input)⟩] := ⟨rfl,rfl⟩

end CWE.LineHeaderLogProtocol
