import Vulnology.Theories.Material
import Vulnology.CWE.CWE112MissingXmlValidation
import Vulnology.CWE.XmlIntakeReplay
import Vulnology.Theories.CheckedAssessment

namespace CWE.XMLIntakeSource

structure Origin where
  inputName : String
  documentDigest : String
  untrusted : Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  origin : Option Origin
  properSchema : Option String
  deriving Lean.FromJson

structure Evidence where
  origin : Origin
  accepted : Bool
  submitted : String
  proper : String
  verdict : Option Bool

abbrev Evidence.intake (e : Evidence) : XMLIntake Unit Origin String where
  origin _ := e.origin
  untrusted o := o.untrusted = true
  accepted _ := e.accepted = true
  properSchema _ := e.proper
  decision _ schema := if schema = e.submitted then e.verdict else none

abbrev Evidence.violation (e : Evidence) := MissingXMLValidation e.intake ()

def inspect (r : Report) (source sr rr : String) (m : Materials) (a : Option Review) : Except Error Evidence := do
  let review ← CheckedInput.require .missingReview a
  r.checkContext source sr rr review.scope review.reportRevision
  let origin ← CheckedInput.require .unknownOrigin review.origin
  if origin.inputName.isEmpty || origin.inputName != r.inputName || origin.documentDigest != r.documentDigest then
    throw .differentOrigin
  let proper ← CheckedInput.require .unknownSchema review.properSchema
  if proper.isEmpty || proper != m.proper then throw .differentSchema
  let observation ← r.observe m
  return ⟨origin, observation.accepted, m.submitted, proper, observation.decision.map DecisionReceipt.valid⟩

def assess (r source sr rr m a) := (inspect r source sr rr m a).map fun e => decide e.violation

theorem positive_iff (r source sr rr m a) : assess r source sr rr m a = .ok true ↔
    ∃ e, inspect r source sr rr m a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr m a) : assess r source sr rr m a = .ok false ↔
    ∃ e, inspect r source sr rr m a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr m a reason) : assess r source sr rr m a = .error reason ↔
    inspect r source sr rr m a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.XMLIntakeSource
