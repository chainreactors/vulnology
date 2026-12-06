import Vulnology.CWE.CallerSpecificationSource
import Vulnology.CWE.CallerSpecificationRelations
import VulnologyExamples.ExpectedBehaviorExamples

namespace CWE.CallerSpecificationExamples

open CallerSpecification.Source

set_option maxRecDepth 4096

/-- A completed exchange omitted a mandatory handshake result. This is a
known outcome, unlike an unavailable observation of the exchange. -/
def omittedStep : CallerSpecification.Model Nat Nat Nat (Option Nat) String where
  behavior specification := {
    inScope context := context = 7
    specified _ subject scenario := subject = 1 ∧ scenario = 2 ∧ specification = "handshake"
    performs _ subject scenario actual := subject = 1 ∧ scenario = 2 ∧ actual = none
    conforms _ _ _ actual := actual = some 9 }
  required context subject scenario origin specification :=
    context = 7 ∧ subject = 1 ∧ scenario = 2 ∧ origin = .protocol ∧ specification = "handshake"

theorem an_observed_omission_can_violate_a_required_specification :
    ImproperFollowingOfSpecificationByCaller omittedStep 7 := by
  refine ⟨.protocol, "handshake", rfl, 1, 2, none, ?_, ?_, ?_⟩ <;>
    simp [SpecifiedBehavior.RequiredModel.forRequirement, omittedStep]

theorem an_unobserved_execution_is_not_an_observed_omission :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with behavior := fun specification =>
          { (omittedStep.behavior specification) with performs := fun _ _ _ _ => False } } 7 := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem an_optional_deviation_remains_440_without_becoming_573 :
    ExpectedBehaviorViolation (omittedStep.behavior "handshake") 7 ∧
      ¬ ImproperFollowingOfSpecificationByCaller
        { omittedStep with required := fun _ _ _ _ _ => False } 7 := by
  constructor
  · refine ⟨rfl, 1, 2, none, ?_, ?_, ?_⟩ <;> simp [omittedStep]
  · exact SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ => id)

theorem another_subject_requirement_cannot_be_borrowed :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ subject _ _ _ => subject = 3 } 7 := by
  rintro ⟨_, _, _, subject, _, _, ⟨specified, required⟩, _, _⟩
  have same : (1 : Nat) = 3 := specified.1.symm.trans required
  cases same

theorem another_scenario_requirement_cannot_be_borrowed :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ _ scenario _ _ => scenario = 3 } 7 := by
  rintro ⟨_, _, _, _, scenario, _, ⟨specified, required⟩, _, _⟩
  have same : (2 : Nat) = 3 := specified.2.1.symm.trans required
  cases same

theorem another_context_requirement_cannot_be_borrowed :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun context _ _ _ _ => context = 8 } 7 := by
  apply SpecifiedBehavior.no_requirements_excludes_attribution
  intro _ _ _ _
  change ¬ (7 : Nat) = 8
  decide

theorem another_specification_requirement_cannot_be_borrowed :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with required := fun _ _ _ _ specification => specification = "other" } 7 := by
  rintro ⟨_, _, _, _, _, _, ⟨specified, required⟩, _, _⟩
  have different : ("handshake" : String) ≠ "other" := by decide
  exact different (specified.2.2.symm.trans required)

theorem no_specification_is_not_a_specification_forbidding_everything :
    ¬ ImproperFollowingOfSpecificationByCaller
      { omittedStep with behavior := fun specification =>
          { (omittedStep.behavior specification) with specified := fun _ _ _ => False } } 7 := by
  rintro ⟨_, _, _, _, _, _, ⟨impossible, _⟩, _⟩
  exact impossible

def permittedAlternatives : CallerSpecification.Model Unit Unit Unit Nat Unit where
  behavior _ := {
    inScope _ := True
    specified _ _ _ := True
    performs _ _ _ actual := actual = 1 ∨ actual = 2
    conforms _ _ _ actual := actual = 1 ∨ actual = 2 }
  required _ _ _ _ _ := True

theorem multiple_permitted_results_are_not_an_incorrect_use :
    ¬ ImproperFollowingOfSpecificationByCaller permittedAlternatives () :=
  SpecifiedBehavior.conforming_required_behaviors_exclude_violation (fun _ _ _ _ _ _ _ performed => performed)

def noCodingRules : CodingStandards.Model Unit Unit Unit :=
  ⟨⟨(), .sourceCode, []⟩, fun _ => True⟩

theorem a_caller_witness_does_not_invent_a_coding_rule_inspection :
    ImproperFollowingOfSpecificationByCaller omittedStep 7 ∧
      ¬ ImproperAdherenceToCodingStandards noCodingRules :=
  ⟨an_observed_omission_can_violate_a_required_specification,
    CodingStandards.no_development_rules_excludes_attribution (by intro _ impossible; cases impossible)⟩

abbrev standard : Standard := ⟨.protocol, "label-protocol", "1"⟩
abbrev input : Input := ⟨ExpectedBehaviorExamples.input, "label-response", standard⟩
abbrev report := ExpectedBehaviorExamples.report
abbrev receipt (required : Option Bool) : Receipt :=
  ⟨"witness-caller-specification/1", input.behavior.toScope, input.usage, standard,
    ExpectedBehaviorExamples.specification "green", required⟩
abbrev evidence : Evidence :=
  ⟨⟨"label", "green", "blue"⟩, input.usage, standard, ExpectedBehaviorExamples.specification "green", true⟩
abbrev history : List (AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownReceipt⟩]

theorem each_independently_established_origin_can_supply_a_requirement (origin : CallerSpecification.Origin) :
    ImproperFollowingOfSpecificationByCaller
      { evidence with standard := { standard with origin := origin } }.model () := by
  rw [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]
  change true = true ∧ ("green" : String) ≠ "blue"
  decide

theorem source_and_requirement_are_inspected_together :
    inspect report input (some (receipt (some true))) = .ok evidence := rfl

theorem source_violation_retains_prior_audit :
    execute 9 report input (some (receipt (some true))) history =
      (.ok true, history ++ [⟨9, .ok true⟩]) := rfl

theorem a_known_inapplicable_requirement_is_a_bound_negative :
    execute 9 report input (some (receipt (some false))) history =
      (.ok false, history ++ [⟨9, .ok false⟩]) := rfl

theorem an_absent_receipt_is_not_known_inapplicability :
    execute 9 report input none history =
      (.error .unknownReceipt, history ++ [⟨9, .error .unknownReceipt⟩]) := rfl

theorem unknown_applicability_is_not_a_safe_result :
    execute 9 report input (some (receipt none)) history =
      (.error .unknownRequirement, history ++ [⟨9, .error .unknownRequirement⟩]) := rfl

theorem another_standard_version_cannot_authorize_this_use :
    assess report input (some { (receipt (some true)) with standard := { standard with version := "2" } }) =
      .error .differentStandard := rfl

theorem another_use_of_the_same_source_cannot_supply_the_requirement :
    assess report input (some { (receipt (some true)) with usage := "other-deployment" }) =
      .error .differentUsage := rfl

theorem an_empty_use_identity_is_not_an_approved_scope :
    assess report { input with usage := "" } (some { (receipt (some true)) with usage := "" }) =
      .error .emptyUsage := rfl

theorem another_origin_cannot_authorize_this_use :
    assess report input (some { (receipt (some true)) with standard := { standard with origin := .framework } }) =
      .error .differentStandard := rfl

theorem another_source_revision_is_rejected :
    assess report input (some { (receipt (some true)) with
      scope := { input.behavior.toScope with revision := "other" } }) = .error .wrongScope := rfl

theorem another_specification_is_rejected :
    assess report input (some { (receipt (some true)) with specification := "other" }) =
      .error .differentSpecification := rfl

theorem known_inapplicability_cannot_hide_unsupported_source :
    execute 9 { report with declaration := ⟨0, 0⟩ } input (some (receipt (some false))) history =
      (.error (.source (.implementation (.invalidDeclarationSpan 0 0))),
       history ++ [⟨9, .error (.source (.implementation (.invalidDeclarationSpan 0 0)))⟩]) := rfl

end CWE.CallerSpecificationExamples
