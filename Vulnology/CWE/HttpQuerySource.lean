import Vulnology.Theories.Material
import Vulnology.CWE.HttpQuery
import Vulnology.CWE.UrlByteCodec
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.HttpQuerySource

structure Observation where
  processedMethod : String
  receivedTarget : String
  query : String
  fields : List (String × String)
  body : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  method : String
  target : String
  observation : Observation
  entrySite : Nat
  pathOperand : SourceByteSpan
  methodOperand : SourceByteSpan
  deriving Lean.FromJson

structure RequestCase where
  name : String
  method : String
  target : String
  body : String
  reportRevision : String
  deriving Lean.FromJson

structure Classification where
  unit : String
  sensitive : Bool
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  cases : List RequestCase
  classes : List Classification
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentOperand
  | unknownCase | ambiguousCase | differentReport | differentRequest | differentDispatch
  | unsupportedTarget | malformedField | tooManyFields | encoding (reason : UrlByteCodec.Failure)
  | unsupportedCharacter | differentQuery | differentFields | unknownClassification (unit : String)
  | ambiguousClassification (unit : String)
  deriving DecidableEq

private def unreserved (c : Char) : Bool :=
  c.toNat < 128 && (c.isAlphanum || "-._~".toList.contains c)

/-- Retain empty fields and separators using kernel-reducible character operations. -/
private def split (text : String) (separator : Char) : List String := Id.run do
  let mut parts := []
  let mut reversed := []
  for c in text.toList do
    if c == separator then
      parts := String.mk reversed.reverse :: parts
      reversed := []
    else
      reversed := c :: reversed
  return (String.mk reversed.reverse :: parts).reverse

private def splitTarget (target : String) : Except Error String := do
  let (path, raw) ← match split target '?' with
    | [path] => pure (path, "")
    | [path, query] => pure (path, query)
    | _ => throw .unsupportedTarget
  if target.length > 4096 || !(['/'].isPrefixOf path.toList) || ['/', '/'].isPrefixOf path.toList ||
      !path.toList.all (fun c => c == '/' || unreserved c) ||
      !raw.toList.all (fun c => unreserved c || "%+&=".toList.contains c) then throw .unsupportedTarget
  return raw

private def formText (raw : String) : Except Error String := do
  match UrlByteCodec.decode .formComponent (raw.toList.map Char.toNat) with
  | .error reason => throw (.encoding reason)
  | .ok bytes =>
    if !bytes.all (fun byte => 32 ≤ byte && byte ≤ 126) then throw .unsupportedCharacter
    return String.mk (bytes.map Char.ofNat)

private def formFields (raw : String) : Except Error (List (String × String)) := do
  if raw.isEmpty then return []
  let fields := split raw '&'
  if fields.length > 16 then throw .tooManyFields
  fields.mapM fun field => do
    let key :: first :: rest := split field '=' | throw .malformedField
    return (← formText key, ← formText ("=".intercalate (first :: rest)))

abbrev Evidence := HttpQuery.Receipt String String

def inspect (r : Report) (source sr rr name : String) (approval : Option Approval) : Except Error Evidence := do
  if r.format != "witness-python-http-query/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if !SourceByteSpan.identifier source r.entrySite "handle" || r.pathOperand.read source != some "request.path" ||
      r.methodOperand.read source != some "request.command" then throw .differentOperand
  let req ← CheckedInput.lookupUnique .unknownCase .ambiguousCase name (a.cases.map fun x => (x.name, x))
  if req.reportRevision != rr then throw .differentReport
  let o := r.observation
  if req.method != r.method || req.target != r.target || req.body != o.body then throw .differentRequest
  if !(["GET", "POST"].contains r.method) || o.processedMethod != r.method || o.receivedTarget != r.target then
    throw .differentDispatch
  let raw ← splitTarget o.receivedTarget
  if raw != o.query then throw .differentQuery
  let fields ← formFields raw
  if fields != o.fields then throw .differentFields
  let units := fields.flatMap fun (key, value) => [key, value]
  let policy := a.classes.map fun c => (c.unit, c.sensitive)
  let sensitive ← units.filterM fun unit =>
    CheckedInput.lookupUnique (.unknownClassification unit) (.ambiguousClassification unit) unit policy
  return ⟨some o.processedMethod, units, sensitive⟩

def assess (r source sr rr name a) := (inspect r source sr rr name a).map HttpQuery.Receipt.hasSensitiveQuery

theorem positive_iff (r source sr rr name a) : assess r source sr rr name a = .ok true ↔
    ∃ e, inspect r source sr rr name a = .ok e ∧ UseOfHttpRequestWithSensitiveQueryString e.model :=
  CheckedAssessment.positive_iff _ _ _ HttpQuery.Receipt.correct

theorem negative_iff (r source sr rr name a) : assess r source sr rr name a = .ok false ↔
    ∃ e, inspect r source sr rr name a = .ok e ∧ ¬ UseOfHttpRequestWithSensitiveQueryString e.model :=
  CheckedAssessment.negative_iff _ _ _ HttpQuery.Receipt.correct

theorem error_iff (r source sr rr name a err) : assess r source sr rr name a = .error err ↔
    inspect r source sr rr name a = .error err := CheckedAssessment.error_iff _ _ _

end CWE.HttpQuerySource
