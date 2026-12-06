import Vulnology.Theories.Material
import Vulnology.CWE.ValidationFramework
import Vulnology.CWE.XmlIntakeReplay
import Vulnology.Theories.CheckedAssessment

namespace CWE.ValidationFramework.XML

open XMLIntakeSource (Report DecisionReceipt Materials)

/-- The host binds a reference execution and the candidate to the same
deployment. A completed libxml2 validation in the reference demonstrates
provision even when the candidate never calls the validator. -/
structure Review where
  deployment : String
  scope : SourcePolicy.Scope
  candidateRevision : String
  referenceRevision : String
  validator : String
  properSchemaDigest : String
  applicable : Option Bool
  deriving Lean.FromJson

structure Revisions where
  source : String
  candidate : String
  reference : String
  document : String
  submitted : String
  proper : String

structure Evidence where
  applicable : Bool
  usedSchema : Option String
  requiredSchema : String

abbrev Evidence.violation (e : Evidence) :=
  ImproperUseOfValidationFramework (one e.applicable e.usedSchema (· = e.requiredSchema)) ()

theorem Evidence.violation_iff (e : Evidence) :
    e.violation ↔ e.applicable = true ∧ e.usedSchema ≠ some e.requiredSchema := by
  rw [Evidence.violation, one_iff]
  simp

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

inductive Error where
  | missingReview | unknownDeployment | unknownApplicability | differentInterpreter | differentLibrary
  | differentContract | noReferenceCall | conflictingDecision
  | candidateReplay (reason : XMLIntakeSource.Error) | referenceReplay (reason : XMLIntakeSource.Error)
  deriving DecidableEq

def inspect (candidate reference : Report) (source document submitted proper : String)
    (ids : Revisions) (review : Option Review) : Except Error Evidence := do
  let a ← CheckedInput.require .missingReview review
  if a.deployment.isEmpty then throw .unknownDeployment
  let applies ← CheckedInput.require .unknownApplicability a.applicable
  if !SourceDigest.isSha256 ids.proper || ids.proper != a.properSchemaDigest then throw .differentContract
  (candidate.checkContext source ids.source ids.candidate a.scope a.candidateRevision).mapError Error.candidateReplay
  (reference.checkContext source ids.source ids.reference a.scope a.referenceRevision).mapError Error.referenceReplay
  if candidate.python_sha256 != reference.python_sha256 then throw .differentInterpreter
  let refMaterials : Materials := ⟨ids.document, ids.proper, document, proper, proper⟩
  let ref ← (reference.observe refMaterials).mapError Error.referenceReplay
  let calibration ← CheckedInput.require .noReferenceCall ref.decision
  if calibration.validator != a.validator then throw .differentLibrary
  let observed ← (candidate.observe ⟨ids.document, ids.submitted, document, submitted, proper⟩).mapError Error.candidateReplay
  let used ← match observed.decision with
    | none => pure none
    | some call => do
      if call.validator != calibration.validator then throw .differentLibrary
      if call.schema == calibration.schema && call.valid != calibration.valid then throw .conflictingDecision
      pure (some call.schema)
  return ⟨applies, used, ids.proper⟩

def assess (c r s d sub p ids a) := (inspect c r s d sub p ids a).map fun e => decide e.violation

theorem positive_iff (c r s d sub p ids a) : assess c r s d sub p ids a = .ok true ↔
    ∃ e, inspect c r s d sub p ids a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (c r s d sub p ids a) : assess c r s d sub p ids a = .ok false ↔
    ∃ e, inspect c r s d sub p ids a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (c r s d sub p ids a cause) : assess c r s d sub p ids a = .error cause ↔
    inspect c r s d sub p ids a = .error cause :=
  CheckedAssessment.error_iff _ _ _

end CWE.ValidationFramework.XML
