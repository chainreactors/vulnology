import VulnologyExamples.ParserInteractionExamples

namespace VulnologyTests.Proofs.ParserInteractionExamples

theorem interaction_unchecked_difference_causes_wrong_peer_expectation : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (ParserInteractionRuntime.execute .unchecked environment (some conflicting) initial request).1.actions =
      initial.actions ++ [⟨55, known conflicting, .accepted (some 1)⟩] ∧
    rightView (known conflicting) = .accepted (some 0) ∧
    InterpretationConflict (model (known conflicting) (observation conflicting false true none) approved) ()
) :=
CWE.ParserInteractionExamples.unchecked_difference_causes_wrong_peer_expectation

theorem interaction_independent_conformance_establishes_435 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ImproperInteraction
      (model (known conflicting) (observation conflicting false true none) approved).toComponentInteraction ()
) :=
CWE.ParserInteractionExamples.independent_conformance_establishes_435

theorem interaction_parser_conformance_is_not_inferred_from_one_input : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in parse .first normal = parse .strict normal ∧ ¬ conforms .first .strict
) :=
CWE.ParserInteractionExamples.parser_conformance_is_not_inferred_from_one_input

theorem interaction_nonconforming_component_does_not_establish_435 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ ImproperInteraction
      (model (known conflicting) (observation conflicting false true none) incorrectSpecification).toComponentInteraction ()
) :=
CWE.ParserInteractionExamples.nonconforming_component_does_not_establish_435

theorem interaction_nonconformance_does_not_erase_436 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in InterpretationConflict
      (model (known conflicting) (observation conflicting false true none) incorrectSpecification) ()
) :=
CWE.ParserInteractionExamples.nonconformance_does_not_erase_436

theorem interaction_checked_retains_1471_but_excludes_436 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in InsufficientlyControlledParserDifferential
      (ParserDifferentialInterpretation.model (known conflicting)
        (observation conflicting false false (some .securityDisagreement))) () ∧
    ¬ InterpretationConflict
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement)) approved) ()
) :=
CWE.ParserInteractionExamples.checked_retains_1471_but_excludes_436

theorem interaction_checked_has_no_incorrect_integrated_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ ImproperInteraction
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement)) approved).toComponentInteraction ()
) :=
CWE.ParserInteractionExamples.checked_has_no_incorrect_integrated_action

theorem interaction_containment_preserves_receipts_error_and_history : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ParserInteractionRuntime.execute .checked environment (some conflicting) initial request =
      (⟨{ machine with parses := machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2] },
        initial.actions, initial.history ++ [⟨55, .completed true false false (some .securityDisagreement)⟩]⟩,
       .completed (known conflicting) (observation conflicting false false (some .securityDisagreement)))
) :=
CWE.ParserInteractionExamples.containment_preserves_receipts_error_and_history

theorem interaction_reported_agreement_cannot_erase_wrong_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in InterpretationConflict (model (known conflicting) (observation conflicting true true none) approved) ()
) :=
CWE.ParserInteractionExamples.reported_agreement_cannot_erase_wrong_action

theorem interaction_downstream_failure_preserves_performed_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (ParserInteractionRuntime.execute .abortAfter environment (some conflicting) initial request).1.actions =
      initial.actions ++ [⟨55, known conflicting, .accepted (some 1)⟩] ∧
    (ParserInteractionRuntime.execute .abortAfter environment (some conflicting) initial request).1.history =
      initial.history ++ [⟨55, .completed true false true (some .downstreamFailed)⟩] ∧
    InterpretationConflict
      (model (known conflicting) (observation conflicting false true (some .downstreamFailed)) approved) ()
) :=
CWE.ParserInteractionExamples.downstream_failure_preserves_performed_action

theorem interaction_legitimate_agreement_remains_available : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (ParserInteractionRuntime.execute .checked environment (some normal) initial request).1.actions =
      initial.actions ++ [⟨55, known normal, .accepted (some 1)⟩] ∧
    ¬ InterpretationConflict (model (known normal) (observation normal true true none) approved) ()
) :=
CWE.ParserInteractionExamples.legitimate_agreement_remains_available

theorem interaction_ordinary_order_difference_is_not_a_wrong_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in parse .first normal ≠ parse .last normal ∧
    ¬ InterpretationConflict (model (known normal) (observation normal true true none) approved) ()
) :=
CWE.ParserInteractionExamples.ordinary_order_difference_is_not_a_wrong_action

theorem interaction_irrelevant_field_difference_is_excluded : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ InterpretationConflict
      (model (known [(20, 7), (10, 1), (20, 0)])
        (observation [(20, 7), (10, 1), (20, 0)] true true none) approved) ()
) :=
CWE.ParserInteractionExamples.irrelevant_field_difference_is_excluded

theorem interaction_missing_field_is_a_real_state : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (ParserInteractionRuntime.execute .checked environment (some []) initial request).1.actions =
      initial.actions ++ [⟨55, known [], .accepted none⟩]
) :=
CWE.ParserInteractionExamples.missing_field_is_a_real_state

theorem interaction_unknown_input_retains_error_without_inventing_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ParserInteractionRuntime.execute .unchecked environment none initial request =
      ({ initial with history := initial.history ++ [⟨55, .unavailable .unknownInput⟩] },
       .unavailable .unknownInput request)
) :=
CWE.ParserInteractionExamples.unknown_input_retains_error_without_inventing_action

theorem interaction_unknown_parser_retains_error_without_inventing_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ParserInteractionRuntime.execute .unchecked { environment with parsers := none } (some conflicting) initial request =
      ({ initial with history := initial.history ++ [⟨55, .unavailable .unknownParsers⟩] },
       .unavailable .unknownParsers request)
) :=
CWE.ParserInteractionExamples.unknown_parser_retains_error_without_inventing_action

theorem interaction_abort_before_parse_has_no_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in (ParserInteractionRuntime.execute .abortBefore environment (some conflicting) initial request).1.actions = initial.actions ∧
    ¬ InterpretationConflict
      (model (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩ approved) ()
) :=
CWE.ParserInteractionExamples.abort_before_parse_has_no_action

theorem interaction_forged_receipts_are_outside_the_bound_model : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ InterpretationConflict
      (model (known conflicting) (observation normal true true none) approved) ()
) :=
CWE.ParserInteractionExamples.forged_receipts_are_outside_the_bound_model

theorem interaction_one_entity_does_not_establish_two_product_conflict : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ InterpretationConflict (model sameEntity ⟨some (receipts sameEntity), false, true, none⟩ approved) ()
) :=
CWE.ParserInteractionExamples.one_entity_does_not_establish_two_product_conflict

theorem interaction_correct_components_can_fail_integration_without_interpretation : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ImproperInteraction capacityInteraction.toComponentInteraction () ∧
    ¬ InterpretationConflict capacityInteraction ()
) :=
CWE.ParserInteractionExamples.correct_components_can_fail_integration_without_interpretation

theorem interaction_an_unrelated_bad_action_is_not_a_perception_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ¬ InterpretationConflict
      { model (known conflicting) (observation conflicting false true none) approved with
        actsOnPerception := fun _ _ _ _ _ _ _ => False } ()
) :=
CWE.ParserInteractionExamples.an_unrelated_bad_action_is_not_a_perception_witness

theorem interaction_checked_all_completed_inputs_exclude_436 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ∀ environment input machine request known observation contracts, (evaluate .checked environment input machine request).2 = .completed known observation → ¬ InterpretationConflict (model known observation contracts) ()
) :=
CWE.ParserInteractionInterpretation.checked_execution_excludes_436

theorem interaction_exact_436_characterization : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ∀ known observation contracts, InterpretationConflict (model known observation contracts) () ↔ Conflict known observation
) :=
CWE.ParserInteractionInterpretation.conflict_iff

theorem interaction_exact_435_characterization : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ∀ known observation contracts, ImproperInteraction (model known observation contracts).toComponentInteraction () ↔ Conflict known observation ∧ conforms known.left.algorithm contracts.left ∧ conforms known.right.algorithm contracts.right
) :=
CWE.ParserInteractionInterpretation.improper_iff

theorem interaction_all_executions_preserve_parser_and_audit : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ∀ program environment input state request, let original := CWE.ParserDifferentialRuntime.execute program environment input state.parser request state.history; (CWE.ParserInteractionRuntime.execute program environment input state request).1.parser = original.1.1 ∧ (CWE.ParserInteractionRuntime.execute program environment input state request).1.history = original.2 ∧ (CWE.ParserInteractionRuntime.execute program environment input state request).2 = original.1.2
) :=
CWE.ParserInteractionRuntime.execution_preserves_parser_and_audit

theorem interaction_all_executions_append_actions : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ∀ program environment input state request, (CWE.ParserInteractionRuntime.execute program environment input state request).1.actions = state.actions ++ performed request.occurrence (CWE.ParserInteractionRuntime.execute program environment input state request).2
) :=
CWE.ParserInteractionRuntime.execution_appends_actions

theorem case_436_without_independent_correctness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in let m := model (known conflicting) (observation conflicting false true none) incorrectSpecification; InterpretationConflict m () ∧ ¬ ImproperInteraction m.toComponentInteraction ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInteractionRuntime CWE.ParserInteractionInterpretation CWE.ParserInteractionExamples in ⟨nonconformance_does_not_erase_436, nonconforming_component_does_not_establish_435⟩

end VulnologyTests.Proofs.ParserInteractionExamples
