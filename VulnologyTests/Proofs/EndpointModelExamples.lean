import VulnologyExamples.EndpointModelExamples

namespace VulnologyTests.Proofs.EndpointModelExamples

theorem case_437_intermediary_omits_a_real_endpoint_behavior : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .unchecked topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.intermediary_omits_a_real_endpoint_behavior

theorem case_437_monitor_can_omit_the_same_behavior : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .unchecked monitor (known conflicting)) ()
) :=
CWE.EndpointModelExamples.monitor_can_omit_the_same_behavior

theorem case_437_ordinary_component_is_not_an_intermediary_or_monitor : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel (model .unchecked ordinary (known conflicting)) ()
) :=
CWE.EndpointModelExamples.ordinary_component_is_not_an_intermediary_or_monitor

theorem case_437_current_input_agreement_does_not_establish_model_completeness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in agrees (known normal) (receipts (known normal)) = true ∧
    IncompleteEndpointModel (model .unchecked topology (known normal)) ()
) :=
CWE.EndpointModelExamples.current_input_agreement_does_not_establish_model_completeness

theorem case_437_current_empty_input_does_not_establish_model_completeness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in agrees (known []) (receipts (known [])) = true ∧
    IncompleteEndpointModel (model .unchecked topology (known [])) ()
) :=
CWE.EndpointModelExamples.current_empty_input_does_not_establish_model_completeness

theorem case_437_checking_contains_actions_without_completing_the_model : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .checked topology (known conflicting)) () ∧
    ¬ IncompleteEndpointModelMayCauseIncorrectAction
      (ParserModelActions.model .checked topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.checking_contains_actions_without_completing_the_model

theorem case_437_missing_model_can_cause_an_unchecked_incorrect_action : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModelMayCauseIncorrectAction
      (ParserModelActions.model .unchecked topology (known normal)) ()
) :=
CWE.EndpointModelExamples.missing_model_can_cause_an_unchecked_incorrect_action

theorem case_437_normal_execution_has_no_current_conflict_but_model_is_incomplete : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ InterpretationConflict
      (ParserInteractionInterpretation.model (known normal) (observation normal true true none)
        ParserInteractionExamples.approved) () ∧
    IncompleteEndpointModel (model .unchecked topology (known normal)) ()
) :=
CWE.EndpointModelExamples.normal_execution_has_no_current_conflict_but_model_is_incomplete

theorem case_437_equal_algorithms_cover_all_input_behaviors : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel (model .unchecked topology completeKnown) ()
) :=
CWE.EndpointModelExamples.equal_algorithms_cover_all_input_behaviors

theorem case_437_an_unused_available_model_is_not_a_437_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel (model .abortBefore topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.an_unused_available_model_is_not_a_437_witness

theorem case_437_reporting_agreement_does_not_complete_the_model : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .reportAgreement topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.reporting_agreement_does_not_complete_the_model

theorem case_437_downstream_failure_does_not_complete_the_model : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in IncompleteEndpointModel (model .abortAfter topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.downstream_failure_does_not_complete_the_model

theorem case_437_endpoint_correctness_is_not_required : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ ParserInteractionInterpretation.conforms right.algorithm .first ∧
    IncompleteEndpointModel (model .unchecked topology (known conflicting)) ()
) :=
CWE.EndpointModelExamples.endpoint_correctness_is_not_required

theorem case_437_an_aspect_of_another_endpoint_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel
      { model .unchecked topology (known conflicting) with
        exhibits := fun _ endpoint _ => endpoint = topology.source } ()
) :=
CWE.EndpointModelExamples.an_aspect_of_another_endpoint_cannot_be_borrowed

theorem case_437_two_distinct_endpoints_are_required : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel
      (model .unchecked { topology with source := topology.destination } (known conflicting)) ()
) :=
CWE.EndpointModelExamples.two_distinct_endpoints_are_required

theorem case_437_other_product_topology_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel
      (model .unchecked { topology with product := (10, 1, 3) } (known conflicting)) ()
) :=
CWE.EndpointModelExamples.other_product_topology_cannot_be_borrowed

theorem case_437_other_snapshot_topology_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ¬ IncompleteEndpointModel
      (model .unchecked { topology with source := (9, 3, 2) } (known conflicting)) ()
) :=
CWE.EndpointModelExamples.other_snapshot_topology_cannot_be_borrowed

theorem case_437_assessment_preserves_positive_result_and_history : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.ok true, audits ++ [⟨55, .ok true⟩])
) :=
CWE.EndpointModelExamples.assessment_preserves_positive_result_and_history

theorem case_437_complete_model_is_assessed_using_its_actual_configuration : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some topology) .checked
      (evaluate .checked completeEnvironment (some conflicting) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩])
) :=
CWE.EndpointModelExamples.complete_model_is_assessed_using_its_actual_configuration

theorem case_437_pre_parse_abort_does_not_invent_model_use : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some topology) .abortBefore
      (evaluate .abortBefore environment (some conflicting) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩])
) :=
CWE.EndpointModelExamples.pre_parse_abort_does_not_invent_model_use

theorem case_437_unknown_topology_is_not_an_ordinary_role : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 none .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.error .unknownTopology, audits ++ [⟨55, .error .unknownTopology⟩])
) :=
CWE.EndpointModelExamples.unknown_topology_is_not_an_ordinary_role

theorem case_437_unknown_input_is_not_replaced_with_empty_input : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked environment none machine request).2 audits =
      (.error (.sourceUnavailable .unknownInput), audits ++ [⟨55, .error (.sourceUnavailable .unknownInput)⟩])
) :=
CWE.EndpointModelExamples.unknown_input_is_not_replaced_with_empty_input

theorem case_437_unavailable_parser_is_not_an_equal_default_model : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked { environment with parsers := none } (some normal) machine request).2 audits =
      (.error (.sourceUnavailable .unknownParsers), audits ++ [⟨55, .error (.sourceUnavailable .unknownParsers)⟩])
) :=
CWE.EndpointModelExamples.unavailable_parser_is_not_an_equal_default_model

theorem case_437_out_of_scope_topology_is_a_retained_error : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.execute 55 (some { topology with product := (10, 1, 3) }) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.error .unboundTopology, audits ++ [⟨55, .error .unboundTopology⟩])
) :=
CWE.EndpointModelExamples.out_of_scope_topology_is_a_retained_error

theorem case_437_a_single_endpoint_does_not_produce_a_safety_certificate : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ParserModelAssessment.assess (some { topology with source := topology.destination }) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 = .error .unboundTopology
) :=
CWE.EndpointModelExamples.a_single_endpoint_does_not_produce_a_safety_certificate

theorem case_437_all_different_algorithms_have_a_real_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ left right field, left ≠ right → ∃ input, project field (parse left input) ≠ project field (parse right input)
) :=
CWE.ParserModelCoverage.different_algorithms_have_behavior_witness

theorem case_437_all_input_agreement_characterizes_equal_algorithms : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ left right field, (∀ input, project field (parse left input) = project field (parse right input)) ↔ left = right
) :=
CWE.ParserModelCoverage.all_input_agreement_iff_same_algorithm

theorem case_437_exact_incomplete_model_characterization : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ program topology known, IncompleteEndpointModel (model program topology known) () ↔ Incomplete program topology known
) :=
CWE.ParserModelCoverage.incomplete_iff

theorem case_437_all_checked_actions_match_endpoint : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ known action, CWE.ParserModelActions.Possible .checked known action → action.2 = project known.field (parse known.right.algorithm action.1)
) :=
CWE.ParserModelActions.checked_action_matches_endpoint

theorem case_437_all_checked_models_exclude_potential_errors : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ topology known, ¬ IncompleteEndpointModelMayCauseIncorrectAction (CWE.ParserModelActions.model .checked topology known) ()
) :=
CWE.ParserModelActions.checked_excludes_potential_incorrect_actions

theorem case_437_unchecked_omission_can_cause_error : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ topology known, IncompleteEndpointModel (model .unchecked topology known) () → IncompleteEndpointModelMayCauseIncorrectAction (CWE.ParserModelActions.model .unchecked topology known) ()
) :=
CWE.ParserModelActions.unchecked_incomplete_model_can_act_incorrectly

theorem case_437_admission_preserves_metadata_for_other_inputs : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ environment input request known other, admit environment (some input) request = .ok known → admit environment (some other) request = .ok { known with input := other }
) :=
CWE.ParserDifferentialInput.admission_preserves_metadata_for_other_inputs

theorem case_437_potential_action_has_real_source_execution : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ environment input request known program action machine, admit environment (some input) request = .ok known → CWE.ParserModelActions.Possible program known action → ∃ observation, (evaluate program environment (some action.1) machine request).2 = .completed { known with input := action.1 } observation ∧ ParserInteractionRuntime.action { known with input := action.1 } observation = some action.2
) :=
CWE.ParserModelActions.possible_action_has_source_execution

theorem case_437_positive_model_assessment_is_exact : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ program topology known, CWE.ParserModelAssessment.assessKnown program topology known = .ok true ↔ IncompleteEndpointModel (model program topology known) ()
) :=
CWE.ParserModelAssessment.positive_assessment_iff

theorem case_437_negative_model_assessment_is_bound : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ program topology known, CWE.ParserModelAssessment.assessKnown program topology known = .ok false ↔ Bound topology known ∧ ¬ IncompleteEndpointModel (model program topology known) ()
) :=
CWE.ParserModelAssessment.negative_assessment_requires_bound_model

theorem case_437_positive_source_assessment_is_exact : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ topology program result, CWE.ParserModelAssessment.assess (some topology) program result = .ok true ↔ ∃ known observation, result = .completed known observation ∧ IncompleteEndpointModel (model program topology known) ()
) :=
CWE.ParserModelAssessment.positive_result_assessment_iff

theorem case_437_negative_source_assessment_is_bound : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ topology program result, CWE.ParserModelAssessment.assess (some topology) program result = .ok false ↔ ∃ known observation, result = .completed known observation ∧ Bound topology known ∧ ¬ IncompleteEndpointModel (model program topology known) ()
) :=
CWE.ParserModelAssessment.negative_result_assessment_iff

theorem case_437_all_assessments_preserve_history : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ occurrence topology program result history, (CWE.ParserModelAssessment.execute occurrence topology program result history).2 = history ++ [⟨occurrence, CWE.ParserModelAssessment.assess topology program result⟩]
) :=
CWE.ParserModelAssessment.all_assessments_preserve_history

theorem case_437_potential_error_requires_root_omission : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ (m : EndpointModelActions Unit Nat Nat Nat Nat Nat), IncompleteEndpointModelMayCauseIncorrectAction m () → IncompleteEndpointModel m.toEndpointModel ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by intro m potential; exact CWE.potential_model_error_requires_incomplete_model potential

theorem case_437_complete_models_exclude_437 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ (m : EndpointModel Unit Nat Nat Nat Nat), (∀ product endpoint model aspect, m.uses () product endpoint model → m.exhibits () endpoint aspect → m.represents () product endpoint model aspect) → ¬ IncompleteEndpointModel m ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by intro m complete; exact CWE.complete_used_models_exclude_437 complete

theorem case_437_unused_models_exclude_437 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ (m : EndpointModel Unit Nat Nat Nat Nat), (∀ product endpoint model, ¬ m.uses () product endpoint model) → ¬ IncompleteEndpointModel m ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by intro m unused; exact CWE.no_used_model_excludes_437 unused

theorem case_437_correct_model_actions_exclude_potential_error : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in ∀ (m : EndpointModelActions Unit Nat Nat Nat Nat Nat), (∀ product endpoint model aspect action, m.omissionMayCause () product endpoint model aspect action → m.correct () product endpoint action) → ¬ IncompleteEndpointModelMayCauseIncorrectAction m ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserModelCoverage CWE.EndpointModelExamples in by intro m correct; exact CWE.correct_model_based_actions_exclude_potential_error correct

end VulnologyTests.Proofs.EndpointModelExamples
