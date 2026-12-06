import Vulnology.Theories.Material
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonSourceSpan

namespace CWE.XMLIntakeSource

structure Sites where
  read : Nat
  gate : Nat
  reject : Nat
  admit : Nat
  append : Nat
  done : Nat
  deriving Lean.FromJson

structure DecisionReceipt where
  document : String
  schema : String
  validator : String
  valid : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sites : Sites
  inputName : String
  document : String
  schema : String
  documentDigest : String
  schemaDigest : String
  check : Bool
  allow : Bool
  decisions : List DecisionReceipt
  accepted : List String
  returned : Bool
  trace : List Nat
  deriving Lean.FromJson

structure Materials where
  documentDigest : String
  submittedDigest : String
  document : String
  submitted : String
  proper : String

inductive Error where
  | missingReview | wrongFormat | differentSource | differentReport | differentScope | invalidSource
  | unknownOrigin | differentOrigin | unknownSchema | differentSchema | differentMaterials
  | missingDecision | extraDecision | differentOperand | missingTool | differentTrace | differentAcceptance
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool :=
  let s := r.sites
  SourceByteSpan.identifier source r.entrySite r.entry &&
    PythonSource.codeBetween source 0 r.entrySite "def" &&
    PythonSource.codeBetween source r.entrySite s.read (r.entry ++ "(feed,schema,check,allow,validate,inbox):") &&
    PythonSource.codeBetween source s.read s.gate "record=feed.read()" &&
    PythonSource.codeBetween source s.gate s.reject "ifcheckandnotvalidate(record,schema):" &&
    PythonSource.codeBetween source s.reject s.admit "returnFalse" &&
    PythonSource.codeBetween source s.admit s.append "ifallow:" &&
    PythonSource.codeBetween source s.append s.done "inbox.append(record)" &&
    PythonSource.codeToEnd source s.done "returnallow" &&
    [(s.read, "record"), (s.gate, "if"), (s.reject, "return"), (s.admit, "if"),
      (s.append, "inbox"), (s.done, "return")].all fun (i, name) => SourceByteSpan.identifier source i name

def Report.checkContext (r : Report) (source sr rr : String) (scope : SourcePolicy.Scope)
    (approvedReport : String) : Except Error Unit := do
  if r.format != "witness-python-xml-intake/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingTool
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || approvedReport != rr then throw .differentReport
  if scope.language != "python" || scope.callable != r.entry then throw .differentScope
  if !r.matchesSource source then throw .invalidSource
  return ()

structure Observation where
  accepted : Bool
  decision : Option DecisionReceipt

def Report.observe (r : Report) (m : Materials) : Except Error Observation := do
  if !SourceDigest.isSha256 r.documentDigest || !SourceDigest.isSha256 r.schemaDigest ||
      r.documentDigest != m.documentDigest || r.schemaDigest != m.submittedDigest ||
      r.document != m.document || r.schema != m.submitted then throw .differentMaterials
  let decision ← match r.check, r.decisions with
    | false, [] => pure none
    | true, [d] => do
      if d.document != r.documentDigest || d.schema != r.schemaDigest then throw .differentOperand
      if !SourceDigest.isSha256 d.validator then throw .missingTool
      pure (some d)
    | true, [] => throw .missingDecision
    | _, _ => throw .extraDecision
  let verdict := decision.map DecisionReceipt.valid
  let s := r.sites
  let accepted := verdict != some false && r.allow
  let tail := if verdict == some false then [s.reject] else
                [s.admit] ++ (if r.allow then [s.append] else []) ++ [s.done]
  if r.trace != [s.read, s.gate] ++ tail then throw .differentTrace
  if r.accepted != (if accepted then [r.documentDigest] else []) || r.returned != accepted then
    throw .differentAcceptance
  return ⟨accepted, decision⟩

end CWE.XMLIntakeSource
