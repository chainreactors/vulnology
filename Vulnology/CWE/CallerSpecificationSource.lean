import Vulnology.CWE.CallerSpecificationRequirement
import Vulnology.CWE.ExpectedBehaviorSource
import Vulnology.Theories.CheckedAssessment

namespace CWE.CallerSpecification.Source

abbrev Standard := CallerSpecification.Standard

structure Input where
  behavior : ExpectedBehavior.Source.Input
  usage : String
  standard : Standard

abbrev Receipt := CallerSpecification.Requirement.Receipt

inductive Failure where
  | source (reason : ExpectedBehavior.Source.Failure)
  | unknownReceipt
  | wrongFormat
  | wrongScope
  | differentUsage
  | differentStandard
  | differentSpecification
  | emptyStandardName
  | emptyStandardVersion
  | emptyUsage
  | unknownRequirement
  deriving DecidableEq

def requirementFailure : CallerSpecification.Requirement.Failure → Failure
  | .wrongFormat => .wrongFormat
  | .wrongScope => .wrongScope
  | .differentUsage => .differentUsage
  | .differentStandard => .differentStandard
  | .differentSpecification => .differentSpecification
  | .emptyStandardName => .emptyStandardName
  | .emptyStandardVersion => .emptyStandardVersion
  | .emptyUsage => .emptyUsage
  | .unknownRequirement => .unknownRequirement

def Receipt.read (receipt : Receipt) (scope : SourcePolicy.Scope) (usage : String) (standard : Standard)
    (specification : String) : Except Failure Bool :=
  (CallerSpecification.Requirement.Receipt.read receipt scope usage standard specification).mapError requirementFailure

structure Evidence where
  behavior : ExpectedBehavior.Source.Evidence
  usage : String
  standard : Standard
  specification : String
  required : Bool
  deriving DecidableEq

def Evidence.model (evidence : Evidence) : Model Unit String
    (ClaimObservation.Claim String Unit String Unit) String (String × Standard × String) where
  behavior key := { evidence.behavior.model with
    inScope context := evidence.behavior.model.inScope context ∧ key = (evidence.usage, evidence.standard, evidence.specification) }
  required _ subject _ origin key := subject = evidence.behavior.callable ∧
    origin = evidence.standard.origin ∧ key = (evidence.usage, evidence.standard, evidence.specification) ∧ evidence.required = true

/-- A known inapplicable standard still cannot hide failed source inspection.
Keep the complete existing source/specification inspection and its errors. -/
def inspect (report : ConstantReturnSource.Report) (input : Input) (receipt : Option Receipt) :
    Except Failure Evidence := do
  let behavior ← (ExpectedBehavior.Source.inspect report input.behavior).mapError Failure.source
  let specification ← CheckedInput.require (.source .unknownSpecification) input.behavior.specification
  let approval ← CheckedInput.require .unknownReceipt receipt
  let required ← approval.read input.behavior.toScope input.usage input.standard specification
  return ⟨behavior, input.usage, input.standard, specification, required⟩

def assess (report : ConstantReturnSource.Report) (input : Input) (receipt : Option Receipt) :
    Except Failure Bool :=
  (inspect report input receipt).map fun evidence =>
    evidence.required && decide (evidence.behavior.expected ≠ evidence.behavior.actual)

def execute (occurrence : Nat) (report : ConstantReturnSource.Report) (input : Input) (receipt : Option Receipt)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess report input receipt) history

theorem receipt_read_preserves_exact_identity (receipt scope usage standard specification required)
    (read : Receipt.read receipt scope usage standard specification = .ok required) :
    receipt.scope = scope ∧ receipt.usage = usage ∧ receipt.standard = standard ∧ receipt.specification = specification ∧
      receipt.required = some required := by
  cases original : CallerSpecification.Requirement.Receipt.read receipt scope usage standard specification <;>
    simp [Receipt.read, original, Except.mapError] at read
  cases read
  exact CallerSpecification.Requirement.receipt_read_preserves_exact_identity _ _ _ _ _ _ original

theorem evidence_violation_iff (evidence : Evidence) :
    ImproperFollowingOfSpecificationByCaller evidence.model () ↔
      evidence.required = true ∧ ExpectedBehaviorViolation evidence.behavior.model () := by
  constructor
  · rintro ⟨origin, key, ⟨inside, _⟩, subject, scenario, actual,
      ⟨specified, _, _, _, required⟩, performed, contrary⟩
    exact ⟨required, inside, subject, scenario, actual, specified, performed, contrary⟩
  · rintro ⟨required, inside, subject, scenario, actual, specified, performed, contrary⟩
    have subjectIdentity : subject = evidence.behavior.callable := performed.1
    exact ⟨evidence.standard.origin, (evidence.usage, evidence.standard, evidence.specification), ⟨inside, rfl⟩,
      subject, scenario, actual, ⟨specified, subjectIdentity, rfl, rfl, required⟩, performed, contrary⟩

theorem positive_assessment_iff (report input receipt) :
    assess report input receipt = .ok true ↔ ∃ evidence, inspect report input receipt = .ok evidence ∧
      ImproperFollowingOfSpecificationByCaller evidence.model () := by
  apply CheckedAssessment.positive_iff
  intro evidence
  simp [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]

theorem negative_assessment_iff (report input receipt) :
    assess report input receipt = .ok false ↔ ∃ evidence, inspect report input receipt = .ok evidence ∧
      ¬ ImproperFollowingOfSpecificationByCaller evidence.model () := by
  apply CheckedAssessment.negative_iff
  intro evidence
  simp [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]

theorem inspection_preserves_source_and_requirement (report input receipt evidence)
    (inspected : inspect report input receipt = .ok evidence) :
    ExpectedBehavior.Source.inspect report input.behavior = .ok evidence.behavior ∧
      input.behavior.specification = some evidence.specification ∧ evidence.standard = input.standard ∧
      evidence.usage = input.usage ∧
      ∃ approval, receipt = some approval ∧ approval.scope = input.behavior.toScope ∧
        approval.usage = input.usage ∧ approval.standard = input.standard ∧ approval.specification = evidence.specification ∧
        approval.required = some evidence.required := by
  cases source : ExpectedBehavior.Source.inspect report input.behavior <;>
    cases specification : input.behavior.specification <;> cases provided : receipt <;>
    simp [inspect, source, specification, provided, CheckedInput.require, bind, Except.bind,
      Except.mapError] at inspected
  rename_i behavior document approval
  cases result : approval.read input.behavior.toScope input.usage input.standard document <;>
    simp [result, pure, Except.pure] at inspected
  cases inspected
  exact ⟨rfl, rfl, rfl, rfl, approval, rfl, receipt_read_preserves_exact_identity _ _ _ _ _ _ result⟩

theorem assessment_preserves_exact_failure (report input receipt reason) :
    assess report input receipt = .error reason ↔ inspect report input receipt = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem all_assessments_preserve_history (occurrence report input receipt history) :
    (execute occurrence report input receipt history).2 =
      history ++ [⟨occurrence, assess report input receipt⟩] := rfl

end CWE.CallerSpecification.Source
