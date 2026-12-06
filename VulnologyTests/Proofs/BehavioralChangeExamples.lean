import VulnologyExamples.BehavioralChangeExamples

namespace VulnologyTests.Proofs.BehavioralChangeExamples

theorem case_439_example_an_unknown_but_manageable_version_change_is_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment evidence.model ()
) :=
CWE.BehavioralChangeExamples.an_unknown_but_manageable_version_change_is_439

theorem case_439_example_a_known_but_unmanageable_change_is_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with known := true, manageable := false } }.model ()
) :=
CWE.BehavioralChangeExamples.a_known_but_unmanageable_change_is_439

theorem case_439_example_known_and_manageable_is_not_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with known := true } }.model ()
) :=
CWE.BehavioralChangeExamples.known_and_manageable_is_not_439

theorem case_439_example_environment_change_does_not_require_a_new_version : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with
        after := { evidence.approval.before with environment := "windows" } } }.model ()
) :=
CWE.BehavioralChangeExamples.environment_change_does_not_require_a_new_version

theorem case_439_example_version_labels_without_a_transition_do_not_establish_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with transitioned := false } }.model ()
) :=
CWE.BehavioralChangeExamples.version_labels_without_a_transition_do_not_establish_439

theorem case_439_example_a_changed_result_without_version_or_environment_change_is_not_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with after := evidence.approval.before } }.model ()
) :=
CWE.BehavioralChangeExamples.a_changed_result_without_version_or_environment_change_is_not_439

theorem case_439_example_changed_versions_with_the_same_behavior_do_not_establish_439 : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment { evidence with final := evidence.initial }.model ()
) :=
CWE.BehavioralChangeExamples.changed_versions_with_the_same_behavior_do_not_establish_439

theorem case_439_example_a_noninteracting_partner_does_not_supply_a_witness : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with interacting := false } }.model ()
) :=
CWE.BehavioralChangeExamples.a_noninteracting_partner_does_not_supply_a_witness

theorem case_439_example_the_same_entity_cannot_supply_both_roles : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in ¬ BehavioralChangeInNewVersionOrEnvironment
      { evidence with approval := { evidence.approval with partner := "service" } }.model ()
) :=
CWE.BehavioralChangeExamples.the_same_entity_cannot_supply_both_roles

theorem case_439_example_different_allowed_execution_samples_do_not_prove_a_behavior_change : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in alternatives.behavior () 0 false () 0 ∧ alternatives.behavior () 0 true () 1 ∧
      ¬ BehavioralChangeInNewVersionOrEnvironment alternatives ()
) :=
CWE.BehavioralChangeExamples.different_allowed_execution_samples_do_not_prove_a_behavior_change

theorem case_439_example_known_removed_functionality_is_a_behavior_change : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment removedCapability ()
) :=
CWE.BehavioralChangeExamples.known_removed_functionality_is_a_behavior_change

theorem case_439_example_a_439_witness_does_not_supply_incorrect_integrated_behavior : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment removedCapability () ∧
      ¬ ImproperInteraction harmlessIntegration ()
) :=
CWE.BehavioralChangeExamples.a_439_witness_does_not_supply_incorrect_integrated_behavior

theorem case_439_example_both_original_declarations_are_observed : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in inspect input (some receipt) = .ok evidence
) :=
CWE.BehavioralChangeExamples.both_original_declarations_are_observed

theorem case_439_example_a_source_change_and_its_result_are_audited : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input (some receipt) history = (.ok true, history ++ [⟨9, .ok true⟩])
) :=
CWE.BehavioralChangeExamples.a_source_change_and_its_result_are_audited

theorem case_439_example_a_known_manageable_source_change_is_a_bound_negative : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input (some { receipt with known := some true }) history =
      (.ok false, history ++ [⟨9, .ok false⟩])
) :=
CWE.BehavioralChangeExamples.a_known_manageable_source_change_is_a_bound_negative

theorem case_439_example_an_absent_receipt_is_not_known_no_change : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input none history =
      (.error .unknownReceipt, history ++ [⟨9, .error .unknownReceipt⟩])
) :=
CWE.BehavioralChangeExamples.an_absent_receipt_is_not_known_no_change

theorem case_439_example_unknown_transition_is_not_an_absent_transition : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input (some { receipt with transitioned := none }) history =
      (.error (.unknownObservation .transition), history ++ [⟨9, .error (.unknownObservation .transition)⟩])
) :=
CWE.BehavioralChangeExamples.unknown_transition_is_not_an_absent_transition

theorem case_439_example_unknown_knowledge_is_not_a_negative_knowledge_observation : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input (some { receipt with known := none }) history =
      (.error (.unknownObservation .knowledge), history ++ [⟨9, .error (.unknownObservation .knowledge)⟩])
) :=
CWE.BehavioralChangeExamples.unknown_knowledge_is_not_a_negative_knowledge_observation

theorem case_439_example_unknown_manageability_is_not_known_inability : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in execute 9 input (some { receipt with manageable := none }) history =
      (.error (.unknownObservation .manageability), history ++ [⟨9, .error (.unknownObservation .manageability)⟩])
) :=
CWE.BehavioralChangeExamples.unknown_manageability_is_not_known_inability

theorem case_439_example_another_partner_cannot_supply_knowledge : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with partner := "other" }) = .error (.wrongBinding .partner)
) :=
CWE.BehavioralChangeExamples.another_partner_cannot_supply_knowledge

theorem case_439_example_another_initial_revision_is_rejected : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with before := { receipt.before with
      scope := { receipt.before.scope with revision := "other" } } }) = .error (.wrongBinding .before)
) :=
CWE.BehavioralChangeExamples.another_initial_revision_is_rejected

theorem case_439_example_another_final_environment_is_rejected : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with after := { receipt.after with environment := "other" } }) =
      .error (.wrongBinding .after)
) :=
CWE.BehavioralChangeExamples.another_final_environment_is_rejected

theorem case_439_example_an_unsupported_initial_source_is_retained : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess { input with before := { input.before with report := { input.before.report with declaration := ⟨0, 0⟩ } } }
      (some receipt) = .error (.source .before (.invalidDeclarationSpan 0 0))
) :=
CWE.BehavioralChangeExamples.an_unsupported_initial_source_is_retained

theorem case_439_example_an_absent_transition_does_not_bypass_final_source_inspection : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess { input with after := { input.after with report := { input.after.report with declaration := ⟨0, 0⟩ } } }
      (some { receipt with transitioned := some false }) =
      .error (.source .after (.invalidDeclarationSpan 0 0))
) :=
CWE.BehavioralChangeExamples.an_absent_transition_does_not_bypass_final_source_inspection

theorem case_439_general_positive_assessment_characterizes_exact_witness : (
∀ (input : CWE.BehavioralChange.Source.Input) (receipt : Option CWE.BehavioralChange.Source.Receipt), CWE.BehavioralChange.Source.assess input receipt = .ok true ↔ ∃ evidence, CWE.BehavioralChange.Source.inspect input receipt = .ok evidence ∧ CWE.BehavioralChangeInNewVersionOrEnvironment evidence.model ()
) :=
CWE.BehavioralChange.Source.positive_assessment_iff

theorem case_439_general_negative_assessment_retains_complete_inspection : (
∀ (input : CWE.BehavioralChange.Source.Input) (receipt : Option CWE.BehavioralChange.Source.Receipt), CWE.BehavioralChange.Source.assess input receipt = .ok false ↔ ∃ evidence, CWE.BehavioralChange.Source.inspect input receipt = .ok evidence ∧ ¬ CWE.BehavioralChangeInNewVersionOrEnvironment evidence.model ()
) :=
CWE.BehavioralChange.Source.negative_assessment_iff

theorem case_439_general_successful_inspection_preserves_both_sources_and_approval : (
∀ (input : CWE.BehavioralChange.Source.Input) (receipt : Option CWE.BehavioralChange.Source.Receipt) (evidence : CWE.BehavioralChange.Source.Evidence), CWE.BehavioralChange.Source.inspect input receipt = .ok evidence → input.before.observe = .ok evidence.initial ∧ input.after.observe = .ok evidence.final ∧ input.approve receipt = .ok evidence.approval
) :=
CWE.BehavioralChange.Source.inspection_preserves_both_sources_and_approval

theorem case_439_general_approved_receipt_preserves_exact_component_pair_and_deployments : (
∀ (receipt : CWE.BehavioralChange.Source.Receipt) (input : CWE.BehavioralChange.Source.Input) (approval : CWE.BehavioralChange.Source.Approval), receipt.read input = .ok approval → receipt.component = input.component ∧ receipt.partner = input.partner ∧ receipt.before = input.before.deployment ∧ receipt.after = input.after.deployment
) :=
CWE.BehavioralChange.Source.receipt_read_preserves_exact_bindings

theorem case_439_general_all_outcomes_retain_complete_prior_history : (
∀ (occurrence : Nat) (input : CWE.BehavioralChange.Source.Input) (receipt : Option CWE.BehavioralChange.Source.Receipt) history, (CWE.BehavioralChange.Source.execute occurrence input receipt history).2 = history ++ [⟨occurrence, CWE.BehavioralChange.Source.assess input receipt⟩]
) :=
CWE.BehavioralChange.Source.all_assessments_preserve_history

theorem case_439_general_singleton_contract_change_is_exact : (
∀ {Outcome : Type} (before after : Outcome), BehaviorDifference.Changed (fun (_ : Unit) outcome => outcome = before) (fun (_ : Unit) outcome => outcome = after) ↔ before ≠ after
) :=
BehaviorDifference.singleton_change_iff

end VulnologyTests.Proofs.BehavioralChangeExamples
