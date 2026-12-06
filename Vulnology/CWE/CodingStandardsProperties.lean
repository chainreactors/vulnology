import Vulnology.CWE.RuleAssessmentProperties
import Vulnology.CWE.CWE710CodingStandards

namespace CWE.CodingStandards

variable {Artifact Site Failure : Type}

theorem violation_requires_approved_coding_rule_and_observed_sites
    (model : Model Artifact Site Failure) :
    ImproperAdherenceToCodingStandards model ↔ ∃ rule ∈ model.assessment.approved,
      model.isDevelopmentRule rule ∧ ∃ sites,
        rule.check model.assessment.artifact = .ok sites ∧ sites ≠ [] := by
  simp only [ImproperAdherenceToCodingStandards, Conventions.Assessment.violatesRules,
    Conventions.Rule.violation_iff_successful_nonempty]

structure Inspection (model : Model Artifact Site Failure) extends Conventions.InspectedRule model.assessment where
  development : model.isDevelopmentRule rule

theorem Inspection.establishes {model : Model Artifact Site Failure} (inspection : Inspection model)
    (nonempty : inspection.sites ≠ []) : ImproperAdherenceToCodingStandards model :=
  ⟨inspection.rule, inspection.approved, inspection.development, inspection.toInspectedRule.violation nonempty⟩

/-- Only conventions independently classified as coding rules can supply the
parent witness. A taxonomy edge alone does not classify an arbitrary rule. -/
theorem convention_violation_establishes_coding_violation
    {model : Model Artifact Site Failure}
    (coding : ∀ rule ∈ model.assessment.approved, model.isDevelopmentRule rule)
    (wrong : InsufficientAdherenceToConventions model.assessment) :
    ImproperAdherenceToCodingStandards model := by
  apply Conventions.Assessment.violatesRules_mono (fun rule approved _ => coding rule approved) wrong

theorem development_rules_violation_iff (assessment : Conventions.Assessment Artifact Site Failure) :
    ImproperAdherenceToCodingStandards (ofDevelopmentRules assessment) ↔
      InsufficientAdherenceToConventions assessment := by
  simp [ImproperAdherenceToCodingStandards, ofDevelopmentRules, InsufficientAdherenceToConventions,
    Conventions.Assessment.violates, Conventions.Assessment.violatesRules]

theorem no_development_rules_excludes_attribution {model : Model Artifact Site Failure}
    (absent : ∀ rule ∈ model.assessment.approved, ¬ model.isDevelopmentRule rule) :
    ¬ ImproperAdherenceToCodingStandards model :=
  Conventions.Assessment.no_selected_rules_excludes_violation absent

theorem conforming_development_rules_exclude_violation {model : Model Artifact Site Failure}
    (conforming : ∀ rule ∈ model.assessment.approved, model.isDevelopmentRule rule →
      rule.conforms model.assessment.artifact) : ¬ ImproperAdherenceToCodingStandards model :=
  Conventions.Assessment.conforming_selected_rules_exclude_violation conforming

end CWE.CodingStandards
