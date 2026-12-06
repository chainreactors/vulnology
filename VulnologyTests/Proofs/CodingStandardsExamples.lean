import VulnologyExamples.CodingStandardsExamples

namespace VulnologyTests.Proofs.CodingStandardsExamples

theorem case_710_a_general_coding_rule_needs_no_style_or_exploit : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [coding]) ∧
      ¬ InappropriateSourceCodeStyle (model [coding]).assessment
) :=
CWE.CodingStandardsExamples.a_general_coding_rule_needs_no_style_or_exploit

theorem case_710_a_conforming_rule_does_not_erase_another_violation : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [clean, coding])
) :=
CWE.CodingStandardsExamples.a_conforming_rule_does_not_erase_another_violation

theorem case_710_coding_rules_can_constrain_development_artifacts : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [coding] .architecture)
) :=
CWE.CodingStandardsExamples.coding_rules_can_constrain_development_artifacts

theorem case_710_a_different_purpose_with_the_same_facet_does_not_supply_a_witness : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in InsufficientAdherenceToConventions (model [other]).assessment ∧
      ¬ ImproperAdherenceToCodingStandards (model [other])
) :=
CWE.CodingStandardsExamples.a_different_purpose_with_the_same_facet_does_not_supply_a_witness

theorem case_710_failure_of_an_unapproved_rule_does_not_supply_a_witness : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in coding.violated () ∧ ¬ ImproperAdherenceToCodingStandards (model [])
) :=
CWE.CodingStandardsExamples.failure_of_an_unapproved_rule_does_not_supply_a_witness

theorem case_710_conforming_selected_rules_exclude_a_witness : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in ¬ ImproperAdherenceToCodingStandards (model [clean, other])
) :=
CWE.CodingStandardsExamples.conforming_selected_rules_exclude_a_witness

theorem case_710_an_out_of_scope_rule_is_not_conforming : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in outside.check () = .error .outsideScope ∧ ¬ outside.conforms () ∧
      ¬ ImproperAdherenceToCodingStandards (model [outside])
) :=
CWE.CodingStandardsExamples.an_out_of_scope_rule_is_not_conforming

theorem case_710_an_inspection_error_is_not_conformance_or_violation : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in failed.check () = .error (.inspection 17) ∧ ¬ failed.conforms () ∧
      ¬ ImproperAdherenceToCodingStandards (model [failed])
) :=
CWE.CodingStandardsExamples.an_inspection_error_is_not_conformance_or_violation

theorem case_710_failed_inspections_do_not_erase_an_observed_witness : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [coding, failed]) ∧
      failed.check () = .error (.inspection 17)
) :=
CWE.CodingStandardsExamples.failed_inspections_do_not_erase_an_observed_witness

theorem case_710_original_source_check_retains_violation_sites : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check policy file "indent" = .ok (.ok [2])
) :=
CWE.CodingStandardsExamples.original_source_check_retains_violation_sites

theorem case_710_a_policy_for_another_artifact_is_rejected : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check policy { file with scope := "other" } "indent" =
      .error (.scopeMismatch "unit" "other")
) :=
CWE.CodingStandardsExamples.a_policy_for_another_artifact_is_rejected

theorem case_710_an_empty_policy_is_not_a_conformance_assessment : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check { policy with rules := [] } file "indent" = .error .noRules
) :=
CWE.CodingStandardsExamples.an_empty_policy_is_not_a_conformance_assessment

theorem case_710_duplicate_rules_are_rejected : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check { policy with rules := policy.rules ++ policy.rules } file "indent" =
      .error (.duplicateRule "indent")
) :=
CWE.CodingStandardsExamples.duplicate_rules_are_rejected

theorem case_710_unknown_rule_syntax_is_not_a_conforming_rule : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check { policy with rules := [⟨"indent", "unrecognized", none⟩] } file "indent" =
      .error (.invalidRule "indent" "unrecognized")
) :=
CWE.CodingStandardsExamples.unknown_rule_syntax_is_not_a_conforming_rule

theorem case_710_missing_rule_is_not_a_conforming_rule : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check policy file "absent" = .error (.missingRule "absent")
) :=
CWE.CodingStandardsExamples.missing_rule_is_not_a_conforming_rule

theorem case_710_unsupported_source_retains_the_original_error : (
open CWE CWE.CodingStandards CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check policy { file with bytes := "body\nbad\rline" } "indent" =
      .ok (.error (.inspection (.unsupportedSeparator 2)))
) :=
CWE.CodingStandardsExamples.unsupported_source_retains_the_original_error

theorem case_710_rule_violation_retains_successful_nonempty_inspection : (
∀ {Artifact Site Failure : Type}, ∀ (rule : CWE.Conventions.Rule Artifact Site Failure) (artifact : Artifact), rule.violated artifact ↔ ∃ sites, rule.check artifact = .ok sites ∧ sites ≠ []
) :=
CWE.Conventions.Rule.violation_iff_successful_nonempty

theorem case_710_rule_conformance_requires_successful_empty_inspection : (
∀ {Artifact Site Failure : Type}, ∀ (rule : CWE.Conventions.Rule Artifact Site Failure) (artifact : Artifact), rule.conforms artifact ↔ rule.check artifact = .ok []
) :=
CWE.Conventions.Rule.conformance_iff_successful_empty

theorem case_710_all_failed_checks_exclude_conformance_and_violation : (
∀ {Artifact Site Failure : Type}, ∀ {rule : CWE.Conventions.Rule Artifact Site Failure} {artifact reason}, rule.check artifact = .error reason → ¬ rule.violated artifact ∧ ¬ rule.conforms artifact
) :=
CWE.Conventions.Rule.failed_check_is_neither_violation_nor_conformance

theorem case_710_rule_selection_monotonicity : (
∀ {Artifact Site Failure : Type}, ∀ {assessment : CWE.Conventions.Assessment Artifact Site Failure} {narrow broad : CWE.Conventions.Rule Artifact Site Failure → Prop}, (∀ rule ∈ assessment.approved, narrow rule → broad rule) → assessment.violatesRules narrow → assessment.violatesRules broad
) :=
CWE.Conventions.Assessment.violatesRules_mono

theorem case_710_no_selected_rules_excludes_a_witness : (
∀ {Artifact Site Failure : Type}, ∀ {assessment : CWE.Conventions.Assessment Artifact Site Failure} {select : CWE.Conventions.Rule Artifact Site Failure → Prop}, (∀ rule ∈ assessment.approved, ¬ select rule) → ¬ assessment.violatesRules select
) :=
CWE.Conventions.Assessment.no_selected_rules_excludes_violation

theorem case_710_all_conforming_selected_rules_exclude_a_witness : (
∀ {Artifact Site Failure : Type}, ∀ {assessment : CWE.Conventions.Assessment Artifact Site Failure} {select : CWE.Conventions.Rule Artifact Site Failure → Prop}, (∀ rule ∈ assessment.approved, select rule → rule.conforms assessment.artifact) → ¬ assessment.violatesRules select
) :=
CWE.Conventions.Assessment.conforming_selected_rules_exclude_violation

theorem case_710_coding_witness_retains_approval_purpose_and_sites : (
∀ {Artifact Site Failure : Type}, ∀ (model : CWE.CodingStandards.Model Artifact Site Failure), CWE.ImproperAdherenceToCodingStandards model ↔ ∃ rule ∈ model.assessment.approved, model.isDevelopmentRule rule ∧ ∃ sites, rule.check model.assessment.artifact = .ok sites ∧ sites ≠ []
) :=
CWE.CodingStandards.violation_requires_approved_coding_rule_and_observed_sites

theorem case_710_convention_relation_requires_coding_rule_classification : (
∀ {Artifact Site Failure : Type}, ∀ {model : CWE.CodingStandards.Model Artifact Site Failure}, (∀ rule ∈ model.assessment.approved, model.isDevelopmentRule rule) → CWE.InsufficientAdherenceToConventions model.assessment → CWE.ImproperAdherenceToCodingStandards model
) :=
CWE.CodingStandards.convention_violation_establishes_coding_violation

theorem case_710_development_rule_interpretation_is_exact : (
∀ {Artifact Site Failure : Type}, ∀ (assessment : CWE.Conventions.Assessment Artifact Site Failure), CWE.ImproperAdherenceToCodingStandards (CWE.CodingStandards.ofDevelopmentRules assessment) ↔ CWE.InsufficientAdherenceToConventions assessment
) :=
CWE.CodingStandards.development_rules_violation_iff

theorem case_710_no_coding_rules_excludes_attribution : (
∀ {Artifact Site Failure : Type}, ∀ {model : CWE.CodingStandards.Model Artifact Site Failure}, (∀ rule ∈ model.assessment.approved, ¬ model.isDevelopmentRule rule) → ¬ CWE.ImproperAdherenceToCodingStandards model
) :=
CWE.CodingStandards.no_development_rules_excludes_attribution

theorem case_710_all_conforming_coding_rules_exclude_violation : (
∀ {Artifact Site Failure : Type}, ∀ {model : CWE.CodingStandards.Model Artifact Site Failure}, (∀ rule ∈ model.assessment.approved, model.isDevelopmentRule rule → rule.conforms model.assessment.artifact) → ¬ CWE.ImproperAdherenceToCodingStandards model
) :=
CWE.CodingStandards.conforming_development_rules_exclude_violation

end VulnologyTests.Proofs.CodingStandardsExamples
