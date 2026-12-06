import Vulnology.Theories.Material
import Vulnology.CWE.TestApplication
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.TestApplication.Source

structure Request where
  path : String
  status : Nat
  body : String
  deriving Lean.FromJson, DecidableEq

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  operation : String
  operationSite : Nat
  callSite : Nat
  literal : SourceByteSpan
  routeSpan : SourceByteSpan
  application : String
  actor : String
  enabled : Bool
  requests : List Request
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  pythonRevision : String
  application : String
  actor : String
  route : String
  operation : String
  literal : String
  mounted : Option Bool
  testUse : Option Bool
  dataSensitive : Option Bool
  operationSensitive : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | differentApplication | differentActor
  | differentMember | differentRoute | unknownMount | differentMount | differentRequests | unknownUse | unknownSensitivity
  deriving DecidableEq

/-- Reconstruct the admitted source layout and bind the literal and operation
to the same handler. Repeated occurrences of a spelling remain distinct. -/
private def layout (r : Report) (src : String) : Bool :=
  let head := "def " ++ r.operation ++ "(label):\n    return label.lower()\n\n\n"
  let guard := head ++ "def " ++ r.entry ++ "(route, enabled):\n    if enabled and route == "
  let call := guard ++ "\"/preview\":\n        return "
  let arg := call ++ r.operation ++ "("
  let lit := "\"SAMPLE_BLUE\""
  src == arg ++ lit ++ ")\n    return None\n" && r.operation != r.entry &&
    !["route","enabled"].contains r.operation &&
    r.operationSite == 4 && r.entrySite == head.utf8ByteSize + 4 && r.callSite == call.utf8ByteSize &&
    SourceByteSpan.identifier src r.entrySite r.entry && SourceByteSpan.identifier src r.operationSite r.operation &&
    r.literal == ⟨arg.utf8ByteSize,(arg ++ lit).utf8ByteSize⟩ &&
    r.routeSpan == ⟨guard.utf8ByteSize,(guard ++ "\"/preview\"").utf8ByteSize⟩

private def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-python-test-application/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope != ⟨"python",sr,r.entry⟩ then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || a.pythonRevision != r.python_sha256 then throw .differentRuntime
  if r.application.isEmpty || a.application != r.application then throw .differentApplication
  if r.actor != "sample-visitor" || a.actor != r.actor then throw .differentActor
  if !layout r src || a.operation != r.operation || a.literal != "SAMPLE_BLUE" then throw .differentMember
  if a.route != "/preview" then throw .differentRoute
  if (← CheckedInput.require .unknownMount a.mounted) != r.enabled then throw .differentMount
  let selected : Request := if r.enabled then ⟨a.route,200,"available"⟩ else ⟨a.route,404,""⟩
  if r.requests != [selected,⟨"/other",404,""⟩] then throw .differentRequests
  return ⟨← CheckedInput.require .unknownUse a.testUse, selected.status == 200,
    ← CheckedInput.require .unknownSensitivity a.dataSensitive,
    ← CheckedInput.require .unknownSensitivity a.operationSensitive⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.meaning
  decideMeaning _ := inferInstance

end CWE.TestApplication.Source
