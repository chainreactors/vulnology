import Vulnology.Theories.Material
import Vulnology.CWE.CWE684SpecifiedFunctionality
import Vulnology.CWE.ExpectedBehaviorSource
import Vulnology.Theories.CheckedAssessment

namespace CWE.PublishedSpecification.Source

abbrev Input := ExpectedBehavior.Source.Input

/-- A host-approved publication observation binds exact specification text and
an independently scoped yes/no/unknown assertion. Mere file presence does not
establish publication. The assertion concerns release to intended users, not
necessarily unrestricted access on the public internet. -/
structure PublicationReceipt where
  specification : String
  assertion : String
  deriving Lean.FromJson

inductive Failure where
  | source (reason : ExpectedBehavior.Source.Failure)
  | unknownPublication
  | differentSpecification
  | publication (reason : SourcePolicy.BooleanError)
  deriving DecidableEq

def PublicationReceipt.read (receipt : PublicationReceipt) (scope : SourcePolicy.Scope)
    (specification : String) : Except Failure Bool :=
  if receipt.specification = specification then
    (SourcePolicy.booleanAssertion scope "# witness specification publication/1"
      "published" receipt.assertion).mapError Failure.publication
  else .error .differentSpecification

structure Evidence where
  behavior : ExpectedBehavior.Source.Evidence
  specification : String
  published : Bool
  deriving DecidableEq

def Evidence.model (evidence : Evidence) : SpecifiedBehavior.PublishedModel Unit String
    (ClaimObservation.Claim String Unit String Unit) String String where
  behavior specification := { evidence.behavior.model with
    inScope context := evidence.behavior.model.inScope context ∧ specification = evidence.specification }
  published _ specification := specification = evidence.specification ∧ evidence.published = true

/-- Reuse complete source/specification inspection. Even a known unpublished
specification cannot turn unavailable or unsupported source into a safe result.
The original source failure and every publication failure remain explicit. -/
def inspect (report : ConstantReturnSource.Report) (input : Input)
    (publication : Option PublicationReceipt) : Except Failure Evidence := do
  let behavior ← (ExpectedBehavior.Source.inspect report input).mapError Failure.source
  let specification ← CheckedInput.require (.source .unknownSpecification) input.specification
  let receipt ← CheckedInput.require .unknownPublication publication
  let published ← receipt.read input.toScope specification
  return ⟨behavior, specification, published⟩

def assess (report : ConstantReturnSource.Report) (input : Input)
    (publication : Option PublicationReceipt) : Except Failure Bool :=
  (inspect report input publication).map fun evidence =>
    evidence.published && decide (evidence.behavior.expected ≠ evidence.behavior.actual)

def execute (occurrence : Nat) (report : ConstantReturnSource.Report) (input : Input)
    (publication : Option PublicationReceipt)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess report input publication) history

theorem publication_read_preserves_identity (receipt scope specification published)
    (read : PublicationReceipt.read receipt scope specification = .ok published) :
    receipt.specification = specification ∧
      SourcePolicy.booleanAssertion scope "# witness specification publication/1"
        "published" receipt.assertion = .ok published := by
  by_cases same : receipt.specification = specification
  · cases assertion : SourcePolicy.booleanAssertion scope "# witness specification publication/1"
        "published" receipt.assertion <;>
      simp [PublicationReceipt.read, same, assertion, Except.mapError] at read
    cases read
    exact ⟨same, rfl⟩
  · simp [PublicationReceipt.read, same] at read

theorem evidence_violation_iff (evidence : Evidence) :
    IncorrectProvisionOfSpecifiedFunctionality evidence.model () ↔
      evidence.published = true ∧ ExpectedBehaviorViolation evidence.behavior.model () := by
  constructor
  · rintro ⟨specification, ⟨rfl, published⟩, ⟨scope, _⟩, violated⟩
    exact ⟨published, scope, violated⟩
  · rintro ⟨published, scope, violated⟩
    exact ⟨evidence.specification, ⟨rfl, published⟩, ⟨scope, rfl⟩, violated⟩

theorem positive_assessment_iff (report input publication) :
    assess report input publication = .ok true ↔ ∃ evidence,
      inspect report input publication = .ok evidence ∧
      IncorrectProvisionOfSpecifiedFunctionality evidence.model () := by
  apply CheckedAssessment.positive_iff
  intro evidence
  simp [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]

theorem negative_assessment_iff (report input publication) :
    assess report input publication = .ok false ↔ ∃ evidence,
      inspect report input publication = .ok evidence ∧
      ¬ IncorrectProvisionOfSpecifiedFunctionality evidence.model () := by
  apply CheckedAssessment.negative_iff
  intro evidence
  simp [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]

theorem assessment_preserves_exact_failure (report input publication reason) :
    assess report input publication = .error reason ↔ inspect report input publication = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem inspection_preserves_source_and_publication (report input publication evidence)
    (inspected : inspect report input publication = .ok evidence) :
    ExpectedBehavior.Source.inspect report input = .ok evidence.behavior ∧
      input.specification = some evidence.specification ∧
      ∃ receipt, publication = some receipt ∧ receipt.specification = evidence.specification ∧
        SourcePolicy.booleanAssertion input.toScope "# witness specification publication/1"
          "published" receipt.assertion = .ok evidence.published := by
  cases source : ExpectedBehavior.Source.inspect report input <;>
    cases specification : input.specification <;> cases receipt : publication <;>
    simp [inspect, source, specification, receipt, CheckedInput.require, bind, Except.bind,
      Except.mapError] at inspected
  rename_i behavior document observedReceipt
  cases result : observedReceipt.read input.toScope document <;>
    simp [result, pure, Except.pure] at inspected
  cases inspected
  exact ⟨rfl, rfl, observedReceipt, rfl, publication_read_preserves_identity _ _ _ _ result⟩

theorem all_assessments_preserve_history (occurrence report input publication history) :
    (execute occurrence report input publication history).2 =
      history ++ [⟨occurrence, assess report input publication⟩] := rfl

end CWE.PublishedSpecification.Source
