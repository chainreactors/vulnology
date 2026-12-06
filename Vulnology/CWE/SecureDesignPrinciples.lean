import Vulnology.CWE.RuleAssessmentProperties

namespace CWE

/-- The assessment covers the product artifacts and rules under review. The host
identifies the rules that express well-established secure design principles
independently of both local approval and the result of the inspection. -/
def ViolationOfSecureDesignPrinciples (assessment : Conventions.Assessment Artifact Site Failure)
    (established : Conventions.Rule Artifact Site Failure → Prop) : Prop :=
  assessment.violatesRules established

namespace SecureDesign

open Conventions

theorem violation_iff (a : Assessment Artifact Site Failure) (established) :
    ViolationOfSecureDesignPrinciples a established ↔ ∃ rule ∈ a.approved,
      established rule ∧ ∃ sites, rule.check a.artifact = .ok sites ∧ sites ≠ [] := by
  simp only [ViolationOfSecureDesignPrinciples, Assessment.violatesRules,
    Rule.violation_iff_successful_nonempty]

/-- Review one named, independently selected principle in the design under
consideration. Conclusions apply only to this rule on this artifact. -/
abbrev underPrinciple (rule : Rule Artifact Site Failure) (artifact : Artifact) : Prop :=
  ViolationOfSecureDesignPrinciples ⟨artifact, .design, [rule]⟩ (· = rule)

theorem underPrinciple_iff (rule : Rule Artifact Site Failure) (artifact : Artifact) :
    underPrinciple rule artifact ↔ rule.violated artifact := by
  simp [underPrinciple, ViolationOfSecureDesignPrinciples, Assessment.violatesRules]

theorem failed_inspection {rule : Rule Artifact Site Failure} {artifact reason}
    (failed : rule.check artifact = .error reason) :
    ¬ underPrinciple rule artifact ∧ ¬ rule.conforms artifact := by
  rw [underPrinciple_iff]
  exact Rule.failed_check_is_neither_violation_nor_conformance failed

theorem unestablished_rules (a : Assessment Artifact Site Failure)
    (established : Rule Artifact Site Failure → Prop)
    (absent : ∀ rule ∈ a.approved, ¬ established rule) :
    ¬ ViolationOfSecureDesignPrinciples a established :=
  Assessment.no_selected_rules_excludes_violation absent

theorem reported_iff (name : String) (sites : Artifact → List Site) (artifact : Artifact) :
    underPrinciple (reportedRule name .general sites) artifact ↔ sites artifact ≠ [] :=
  (underPrinciple_iff _ _).trans (reportedRule_violated_iff _ _ _ _)

end SecureDesign
end CWE
