import Vulnology.CWE.CWE440ExpectedBehaviorViolation
import Vulnology.Theories.ClaimObservationSpecification
import Vulnology.Theories.ReturnValueSpecification
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedAssessment

namespace CWE.ExpectedBehavior.Source

structure Input extends SourcePolicy.Scope where
  source : String
  specification : Option String

inductive Failure where
  | unknownSpecification
  | specification (reason : ReturnValueSpecification.Error)
  | implementation (reason : ConstantReturnSource.Error)
  deriving DecidableEq

structure Evidence where
  callable : String
  expected : String
  actual : String
  deriving DecidableEq

def Evidence.model (evidence : Evidence) : SpecifiedBehavior.Model Unit String
    (ClaimObservation.Claim String Unit String Unit) String :=
  ClaimObservation.specifiedBehavior [⟨evidence.callable, (), evidence.expected, ()⟩]
    ⟨evidence.callable, fun () => some evidence.actual⟩

def Input.approved (input : Input) : Except Failure String := do
  let specification ← CheckedInput.require .unknownSpecification input.specification
  (ReturnValueSpecification.read input.toScope "# witness behavior specification/1" specification).mapError
    Failure.specification

/-- The existing language parser selects the declaration; the shared Lean
reader independently reads its full original bytes. Unsupported behavior and
missing specifications remain typed errors, never a default return value. -/
def inspect (report : ConstantReturnSource.Report) (input : Input) : Except Failure Evidence := do
  let expected ← input.approved
  let actual ← (report.observe input.language input.revision input.callable input.source).mapError
    Failure.implementation
  return ⟨input.callable, expected, actual⟩

def assess (report : ConstantReturnSource.Report) (input : Input) : Except Failure Bool :=
  (inspect report input).map fun evidence => decide (evidence.expected ≠ evidence.actual)

def execute (occurrence : Nat) (report : ConstantReturnSource.Report) (input : Input)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id occurrence (assess report input) history

theorem evidence_violation_iff (evidence : Evidence) :
    ExpectedBehaviorViolation evidence.model () ↔ evidence.expected ≠ evidence.actual := by
  change SpecifiedBehavior.Violation (ClaimObservation.specifiedBehavior _ _) () ↔ _
  rw [ClaimObservation.specification_violation_iff_contradicted]
  simp [ClaimObservation.Contradicted, ClaimObservation.Claim.contradicted_iff]

theorem positive_assessment_iff (report input) :
    assess report input = .ok true ↔ ∃ evidence, inspect report input = .ok evidence ∧
      ExpectedBehaviorViolation evidence.model () := by
  apply CheckedAssessment.positive_iff
  intro evidence
  simp [evidence_violation_iff]

theorem negative_assessment_iff (report input) :
    assess report input = .ok false ↔ ∃ evidence, inspect report input = .ok evidence ∧
      ¬ ExpectedBehaviorViolation evidence.model () := by
  apply CheckedAssessment.negative_iff
  intro evidence
  simp [evidence_violation_iff]

theorem assessment_preserves_exact_failure (report input reason) :
    assess report input = .error reason ↔ inspect report input = .error reason :=
  CheckedAssessment.error_iff _ _ _

theorem inspection_preserves_specification_and_source (report input evidence)
    (inspected : inspect report input = .ok evidence) :
    input.approved = .ok evidence.expected ∧
      report.observe input.language input.revision input.callable input.source = .ok evidence.actual ∧
      evidence.callable = input.callable := by
  cases policy : input.approved <;>
    cases actual : report.observe input.language input.revision input.callable input.source <;>
    simp [inspect, policy, actual, bind, Except.bind, Except.mapError, pure, Except.pure] at inspected
  cases inspected
  exact ⟨rfl, rfl, rfl⟩

theorem all_assessments_preserve_history (occurrence report input history) :
    (execute occurrence report input history).2 = history ++ [⟨occurrence, assess report input⟩] := rfl

end CWE.ExpectedBehavior.Source
