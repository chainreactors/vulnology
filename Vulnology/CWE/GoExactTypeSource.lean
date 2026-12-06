import Vulnology.Theories.Material
import Vulnology.CWE.ExactTypeValidation
import Vulnology.Theories.GoInterfaceAssertion
import Vulnology.Theories.CheckedAssessment

namespace CWE.TypeValidation.GoSource

/-- The host designates this particular check and the exact declared type
required at its input. The report digest pins its source, function and operand. -/
structure Requirement where
  reportRevision : String
  element : GoInterfaceAssertion.NameSite
  expectedPointer : Bool
  deriving Lean.FromJson

inductive Error where
  | report (reason : GoInterfaceAssertion.Error)
  | missingRequirement | differentReport | differentElement
  deriving DecidableEq

abbrev Observation := ExactCheck (GoInterfaceAssertion.NameSite × Bool)

def inspect (r : GoInterfaceAssertion.Report) (source revision digest : String)
    (requirement : Option Requirement) : Except Error Observation := do
  let _ ← (r.read source revision).mapError Error.report
  let a ← CheckedInput.require .missingRequirement requirement
  if a.reportRevision != digest then throw .differentReport
  if a.element != r.element then throw .differentElement
  return ⟨(r.element, r.pointer), (a.element, a.expectedPointer), r.implements⟩

def assess (r source revision digest a) := (inspect r source revision digest a).map ExactCheck.wrong

theorem positive_iff (r source revision digest a) : assess r source revision digest a = .ok true ↔
    ∃ e, inspect r source revision digest a = .ok e ∧ ImproperTypeValidation e.model () :=
  CheckedAssessment.positive_iff _ _ _ ExactCheck.wrong_iff

theorem negative_iff (r source revision digest a) : assess r source revision digest a = .ok false ↔
    ∃ e, inspect r source revision digest a = .ok e ∧ ¬ ImproperTypeValidation e.model () :=
  CheckedAssessment.negative_iff _ _ _ ExactCheck.wrong_iff

theorem error_iff (r source revision digest a reason) : assess r source revision digest a = .error reason ↔
    inspect r source revision digest a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.TypeValidation.GoSource
