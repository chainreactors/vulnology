import VulnologyExamples.CallerSpecificationExamples

namespace VulnologyTests.Proofs.CallerSpecificationExamples

theorem case_573_an_observed_omission_can_violate_a_required_specification : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ImproperFollowingOfSpecificationByCaller omittedStep 7
) :=
CWE.CallerSpecificationExamples.an_observed_omission_can_violate_a_required_specification

theorem case_573_an_unobserved_execution_is_not_an_observed_omission : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with behavior := fun specification =>
          { (omittedStep.behavior specification) with performs := fun _ _ _ _ => False } } 7
) :=
CWE.CallerSpecificationExamples.an_unobserved_execution_is_not_an_observed_omission

theorem case_573_an_optional_deviation_remains_440_without_becoming_573 : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ExpectedBehaviorViolation (omittedStep.behavior "handshake") 7 ∧
      ¬ ImproperFollowingOfSpecificationByCaller
        { omittedStep with required := fun _ _ _ _ _ => False } 7
) :=
CWE.CallerSpecificationExamples.an_optional_deviation_remains_440_without_becoming_573

theorem case_573_another_subject_requirement_cannot_be_borrowed : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ subject _ _ _ => subject = 3 } 7
) :=
CWE.CallerSpecificationExamples.another_subject_requirement_cannot_be_borrowed

theorem case_573_another_scenario_requirement_cannot_be_borrowed : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ _ scenario _ _ => scenario = 3 } 7
) :=
CWE.CallerSpecificationExamples.another_scenario_requirement_cannot_be_borrowed

theorem case_573_another_context_requirement_cannot_be_borrowed : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun context _ _ _ _ => context = 8 } 7
) :=
CWE.CallerSpecificationExamples.another_context_requirement_cannot_be_borrowed

theorem case_573_another_specification_requirement_cannot_be_borrowed : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ _ _ _ specification => specification = "other" } 7
) :=
CWE.CallerSpecificationExamples.another_specification_requirement_cannot_be_borrowed

theorem case_573_no_specification_is_not_a_specification_forbidding_everything : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with behavior := fun specification =>
          { (omittedStep.behavior specification) with specified := fun _ _ _ => False } } 7
) :=
CWE.CallerSpecificationExamples.no_specification_is_not_a_specification_forbidding_everything

theorem case_573_multiple_permitted_results_are_not_an_incorrect_use : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ¬ ImproperFollowingOfSpecificationByCaller permittedAlternatives ()
) :=
CWE.CallerSpecificationExamples.multiple_permitted_results_are_not_an_incorrect_use

theorem case_573_a_caller_witness_does_not_invent_a_coding_rule_inspection : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ImproperFollowingOfSpecificationByCaller omittedStep 7 ∧
      ¬ ImproperAdherenceToCodingStandards noCodingRules
) :=
CWE.CallerSpecificationExamples.a_caller_witness_does_not_invent_a_coding_rule_inspection

theorem case_573_each_independently_established_origin_can_supply_a_requirement : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in ∀ (origin : CallerSpecification.Origin), ImproperFollowingOfSpecificationByCaller
      { evidence with standard := { standard with origin := origin } }.model ()
) :=
CWE.CallerSpecificationExamples.each_independently_established_origin_can_supply_a_requirement

theorem case_573_source_and_requirement_are_inspected_together : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in inspect report input (some (receipt (some true))) = .ok evidence
) :=
CWE.CallerSpecificationExamples.source_and_requirement_are_inspected_together

theorem case_573_source_violation_retains_prior_audit : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in execute 9 report input (some (receipt (some true))) history =
      (.ok true, history ++ [⟨9, .ok true⟩])
) :=
CWE.CallerSpecificationExamples.source_violation_retains_prior_audit

theorem case_573_a_known_inapplicable_requirement_is_a_bound_negative : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in execute 9 report input (some (receipt (some false))) history =
      (.ok false, history ++ [⟨9, .ok false⟩])
) :=
CWE.CallerSpecificationExamples.a_known_inapplicable_requirement_is_a_bound_negative

theorem case_573_an_absent_receipt_is_not_known_inapplicability : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in execute 9 report input none history =
      (.error .unknownReceipt, history ++ [⟨9, .error .unknownReceipt⟩])
) :=
CWE.CallerSpecificationExamples.an_absent_receipt_is_not_known_inapplicability

theorem case_573_unknown_applicability_is_not_a_safe_result : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in execute 9 report input (some (receipt none)) history =
      (.error .unknownRequirement, history ++ [⟨9, .error .unknownRequirement⟩])
) :=
CWE.CallerSpecificationExamples.unknown_applicability_is_not_a_safe_result

theorem case_573_another_standard_version_cannot_authorize_this_use : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with standard := { standard with version := "2" } }) =
      .error .differentStandard
) :=
CWE.CallerSpecificationExamples.another_standard_version_cannot_authorize_this_use

theorem case_573_another_use_of_the_same_source_cannot_supply_the_requirement : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with usage := "other-deployment" }) =
      .error .differentUsage
) :=
CWE.CallerSpecificationExamples.another_use_of_the_same_source_cannot_supply_the_requirement

theorem case_573_an_empty_use_identity_is_not_an_approved_scope : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report { input with usage := "" } (some { (receipt (some true)) with usage := "" }) =
      .error .emptyUsage
) :=
CWE.CallerSpecificationExamples.an_empty_use_identity_is_not_an_approved_scope

theorem case_573_another_origin_cannot_authorize_this_use : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with standard := { standard with origin := .framework } }) =
      .error .differentStandard
) :=
CWE.CallerSpecificationExamples.another_origin_cannot_authorize_this_use

theorem case_573_another_source_revision_is_rejected : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with
      scope := { input.behavior.toScope with revision := "other" } }) = .error .wrongScope
) :=
CWE.CallerSpecificationExamples.another_source_revision_is_rejected

theorem case_573_another_specification_is_rejected : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with specification := "other" }) =
      .error .differentSpecification
) :=
CWE.CallerSpecificationExamples.another_specification_is_rejected

theorem case_573_known_inapplicability_cannot_hide_unsupported_source : (
open CWE CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in execute 9 { report with declaration := ⟨0, 0⟩ } input (some (receipt (some false))) history =
      (.error (.source (.implementation (.invalidDeclarationSpan 0 0))),
       history ++ [⟨9, .error (.source (.implementation (.invalidDeclarationSpan 0 0)))⟩])
) :=
CWE.CallerSpecificationExamples.known_inapplicability_cannot_hide_unsupported_source

end VulnologyTests.Proofs.CallerSpecificationExamples
