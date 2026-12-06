import Vulnology.Theories.Material
import Vulnology.CWE.StorageMethodSet
import Vulnology.Theories.GoInterfaceAssertion
import Vulnology.Theories.CheckedAssessment

namespace CWE.StorageMethods.Source

structure Approval where
  sourceRevision : String
  reportRevision : String
  entry : String
  element : String
  pointer : Bool
  protocol : String
  operations : List String
  role : String
  eligible : Bool
  deriving Lean.FromJson

inductive Error where
  | report (reason : GoInterfaceAssertion.Error) | missingApproval | differentSource | differentReport
  | differentEntry | differentReceiver | differentProtocol | differentPurpose | differentOperations
  | serializationArity
  deriving DecidableEq

/-- The host identifies the complete storage protocol and its role. Go's
structural assertion supplies the available methods for this exact receiver. -/
def inspect (q : Rule) (r : GoInterfaceAssertion.Report) (source sr rr : String)
    (approval : Option Approval) : Except Error Evidence := do
  let methods ← (r.read source sr).mapError Error.report
  let a ← CheckedInput.require .missingApproval approval
  if a.sourceRevision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if a.entry != r.function then throw .differentEntry
  if a.element != r.element.name || a.pointer != r.pointer then throw .differentReceiver
  if a.protocol != r.protocol.name then throw .differentProtocol
  let role := match q with | .serialization => "serialization" | .comparison => "comparison"
  if a.role != role then throw .differentPurpose
  let names := r.methods.map (·.required.name)
  if !a.operations.Nodup || names.length != a.operations.length || !names.all a.operations.contains then
    throw .differentOperations
  if q == .serialization && names.length != 1 then throw .serializationArity
  return ⟨r.operand, a.eligible, r.methods.map (·.required.site), methods⟩

def assess (q r source sr rr a) := (inspect q r source sr rr a).map q.test

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ q.meaning e := CheckedAssessment.positive_iff _ _ _ q.correct

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ ¬ q.meaning e := CheckedAssessment.negative_iff _ _ _ q.correct

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect q r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.StorageMethods.Source
