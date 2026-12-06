import Vulnology.Theories.Material
import Vulnology.CWE.InitializerInput
import Vulnology.Theories.SourceOperands

namespace CWE.DataInitializerSource

structure Assignment where
  name : String
  site : Nat
  statement : SourceByteSpan
  value : SourceByteSpan
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  caller : SourceDeclaration.Function
  «local» : Assignment
  returned : Nat
  binding : Option Nat
  constant : Option Assignment
  deriving Lean.FromJson

inductive Value where
  | text (s : String) | integer (n : Int) | boolean (b : Bool) | argument (site : Nat)
  deriving DecidableEq

structure Observed extends LiteralConstants.Use Nat Value Nat where
  staticConstantElement : Bool

def Observed.interpret (o : Observed) (fixed : Bool) : InitializerInput Nat Value Nat :=
  ⟨o.toUse, fixed, match o.value with | .integer _ => true | _ => false, o.staticConstantElement⟩

inductive Error where
  | source (reason : SourceOperands.Error)
  | invalidAssignment (site : Nat) | invalidReturn | unsupportedLiteral (site : Nat)
  | invalidBinding | unknownTarget (site : Nat)
  deriving DecidableEq

private def segment (source : String) (left right : Nat) : Except Error String :=
  CheckedInput.require (.source .invalidSpan) ((SourceByteSpan.mk left right).read source)

private def layout (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def trimLayout (s : String) : List Char :=
  ((s.toList.dropWhile layout).reverse.dropWhile layout).reverse

private def Assignment.read (d : Assignment) (source language : String) (fileConstant : Bool) : Except Error String := do
  let err := Error.invalidAssignment d.site
  if !(d.statement.start_byte ≤ d.site && d.site + d.name.utf8ByteSize < d.value.start_byte &&
      d.value.start_byte < d.value.end_byte && d.value.end_byte ≤ d.statement.end_byte &&
      SourceByteSpan.identifier source d.site d.name) then throw err
  let keyword := trimLayout (← segment source d.statement.start_byte d.site)
  let op := trimLayout (← segment source (d.site + d.name.utf8ByteSize) d.value.start_byte)
  let suffix := trimLayout (← segment source d.value.end_byte d.statement.end_byte)
  let valid := if fileConstant then keyword == "const".toList && op == ['=']
    else if language == "go" then (keyword.isEmpty && op == [':', '=']) || (keyword == "var".toList && op == ['='])
    else (keyword == "let".toList || keyword == "const".toList) && op == ['=']
  if !valid || (!suffix.isEmpty && suffix != [';']) then throw err
  return ← segment source d.value.start_byte d.value.end_byte

private def readLiteral (language raw : String) (site : Nat) : Except Error Value := do
  let err := Error.unsupportedLiteral site
  if raw == "true" || raw == "false" then return .boolean (raw == "true")
  match raw.toList with
  | '"' :: tail =>
    if tail.getLast? != some '"' || !(tail.dropLast.all fun c => ' ' ≤ c && c ≤ '~' && c != '"' && c != '\\') then throw err
    return .text (String.mk tail.dropLast)
  | cs =>
    let digits := if cs.head? == some '-' then cs.drop 1 else cs
    if digits.length > 19 || (digits.length > 1 && digits.head? == some '0') then throw err
    let n ← CheckedInput.require err (Decimal.parseInteger cs)
    if !SourceOperands.signed64 n || (language == "typescript" && n.natAbs ≥ 2^53) then throw err
    return .integer n

/-- The return is of this local, initialized by the sole preceding statement.
A compiler-resolved file constant and a same-spelled parameter are different origins. -/
def Report.read (r : Report) (scope : SourcePolicy.Scope) (source : String) (site : Nat) : Except Error Observed := do
  if r.format != "witness-data-initializer-source/1" then throw (.source .wrongFormat)
  if scope.language != r.language || scope.callable != r.function || r.caller.name != r.function then throw (.source .wrongScope)
  if scope.revision != r.source_sha256 then throw (.source .wrongRevision)
  if r.language != "typescript" && r.language != "go" then throw (.source .unsupportedTarget)
  (SourceOperands.readDeclarationHeader source r.caller).mapError Error.source
  let last ← (SourceOperands.readParameterSites source r.caller).mapError Error.source
  let types := if r.language == "go" then ["int", "bool", "string"] else ["number", "boolean", "string"]
  if r.caller.parameters.length > 64 || !(r.caller.parameters.all fun p => types.contains p.type) then throw (.source .invalidParameters)
  let d := r.«local»
  let expr ← d.read source r.language false
  let stop := r.caller.declaration.end_byte
  if !(last < d.statement.start_byte && d.statement.end_byte < r.returned &&
      r.returned + d.name.utf8ByteSize < stop && SourceByteSpan.identifier source r.returned d.name) then throw .invalidReturn
  let ret := trimLayout (← segment source d.statement.end_byte r.returned)
  let endBody := trimLayout (← segment source (r.returned + d.name.utf8ByteSize) (stop - 1))
  let returnedToken := match ret with | ';' :: tail => tail.dropWhile layout | _ => ret
  if returnedToken != "return".toList || (!endBody.isEmpty && endBody != [';']) then throw .invalidReturn
  match r.binding, r.constant with
  | none, none =>
    let v ← readLiteral r.language expr d.value.start_byte
    if site != d.site then throw (.unknownTarget site)
    return ⟨⟨site, v, .literal⟩, false⟩
  | some id, none =>
    let p ← CheckedInput.require .invalidBinding (r.caller.parameters.find? (·.site == id))
    if expr != p.name || !SourceByteSpan.identifier source d.value.start_byte p.name then throw .invalidBinding
    if site != d.site then throw (.unknownTarget site)
    return ⟨⟨site, .argument id, .symbolic id⟩, false⟩
  | some id, some c =>
    if c.site != id || expr != c.name || !SourceByteSpan.identifier source d.value.start_byte c.name ||
        r.caller.parameters.any (·.name == c.name) ||
        !(c.statement.end_byte ≤ r.caller.declaration.start_byte || stop ≤ c.statement.start_byte) then throw .invalidBinding
    let v ← readLiteral r.language (← c.read source r.language true) c.value.start_byte
    if site == c.site then return ⟨⟨site, v, .literal⟩, true⟩
    if site == d.site then return ⟨⟨site, v, .symbolic id⟩, false⟩
    throw (.unknownTarget site)
  | none, some _ => throw .invalidBinding

end CWE.DataInitializerSource
