import Vulnology.CWE.ParserModelActions
import Vulnology.CWE.ParserModelAssessment
import VulnologyExamples.ParserInteractionExamples
import Vulnology.CWE.ParserDifferentialAdmissionProperties

namespace CWE.EndpointModelExamples

open ParserDifferentialInput ParserDifferentialRuntime ParserDifferentialExamples
open ParserModelCoverage

abbrev topology : Topology := ⟨leftKey, (10, 3, 2), rightKey, .intermediary⟩
abbrev monitor : Topology := { topology with role := .monitor }
abbrev ordinary : Topology := { topology with role := .ordinary }
abbrev completeKnown : Known := { known conflicting with right := { right with algorithm := .first } }
abbrev completeEnvironment : Environment :=
  { environment with parsers := some [(leftKey, some left), (rightKey, some { right with algorithm := .first })] }
abbrev audits : List (AuditedEvaluation.Audit (Except ParserModelAssessment.Failure Bool)) :=
  [⟨7, .error .unknownTopology⟩]

theorem intermediary_omits_a_real_endpoint_behavior :
    IncompleteEndpointModel (model .unchecked topology (known conflicting)) () :=
  (incomplete_iff _ _ _).mpr (by decide)

theorem monitor_can_omit_the_same_behavior :
    IncompleteEndpointModel (model .unchecked monitor (known conflicting)) () :=
  (incomplete_iff _ _ _).mpr (by decide)

theorem ordinary_component_is_not_an_intermediary_or_monitor :
    ¬ IncompleteEndpointModel (model .unchecked ordinary (known conflicting)) () := by
  rw [incomplete_iff]
  decide

theorem current_input_agreement_does_not_establish_model_completeness :
    agrees (known normal) (receipts (known normal)) = true ∧
    IncompleteEndpointModel (model .unchecked topology (known normal)) () :=
  ⟨rfl, (incomplete_iff _ _ _).mpr (by decide)⟩

theorem current_empty_input_does_not_establish_model_completeness :
    agrees (known []) (receipts (known [])) = true ∧
    IncompleteEndpointModel (model .unchecked topology (known [])) () :=
  ⟨rfl, (incomplete_iff _ _ _).mpr (by decide)⟩

theorem checking_contains_actions_without_completing_the_model :
    IncompleteEndpointModel (model .checked topology (known conflicting)) () ∧
    ¬ IncompleteEndpointModelMayCauseIncorrectAction
      (ParserModelActions.model .checked topology (known conflicting)) () :=
  ⟨(incomplete_iff _ _ _).mpr (by decide), ParserModelActions.checked_excludes_potential_incorrect_actions _ _⟩

theorem missing_model_can_cause_an_unchecked_incorrect_action :
    IncompleteEndpointModelMayCauseIncorrectAction
      (ParserModelActions.model .unchecked topology (known normal)) () :=
  ParserModelActions.unchecked_incomplete_model_can_act_incorrectly _ _
    current_input_agreement_does_not_establish_model_completeness.2

theorem normal_execution_has_no_current_conflict_but_model_is_incomplete :
    ¬ InterpretationConflict
      (ParserInteractionInterpretation.model (known normal) (observation normal true true none)
        ParserInteractionExamples.approved) () ∧
    IncompleteEndpointModel (model .unchecked topology (known normal)) () :=
  ⟨ParserInteractionExamples.legitimate_agreement_remains_available.2,
    current_input_agreement_does_not_establish_model_completeness.2⟩

theorem equal_algorithms_cover_all_input_behaviors :
    ¬ IncompleteEndpointModel (model .unchecked topology completeKnown) () :=
  equal_algorithms_cover_all_endpoint_behaviors _ _ _ rfl

theorem an_unused_available_model_is_not_a_437_witness :
    ¬ IncompleteEndpointModel (model .abortBefore topology (known conflicting)) () := by
  rw [incomplete_iff]
  decide

theorem reporting_agreement_does_not_complete_the_model :
    IncompleteEndpointModel (model .reportAgreement topology (known conflicting)) () :=
  (incomplete_iff _ _ _).mpr (by decide)

theorem downstream_failure_does_not_complete_the_model :
    IncompleteEndpointModel (model .abortAfter topology (known conflicting)) () :=
  (incomplete_iff _ _ _).mpr (by decide)

theorem endpoint_correctness_is_not_required :
    ¬ ParserInteractionInterpretation.conforms right.algorithm .first ∧
    IncompleteEndpointModel (model .unchecked topology (known conflicting)) () := by
  refine ⟨?_, intermediary_omits_a_real_endpoint_behavior⟩
  intro conforming
  have impossible := conforming conflicting
  have different : parse right.algorithm conflicting ≠ parse .first conflicting := by decide
  exact different impossible

theorem an_aspect_of_another_endpoint_cannot_be_borrowed :
    ¬ IncompleteEndpointModel
      { model .unchecked topology (known conflicting) with
        exhibits := fun _ endpoint _ => endpoint = topology.source } () := by
  apply complete_used_models_exclude_437
  rintro product endpoint algorithm aspect ⟨_, rfl, _, _⟩ actual
  cases actual

theorem two_distinct_endpoints_are_required :
    ¬ IncompleteEndpointModel
      (model .unchecked { topology with source := topology.destination } (known conflicting)) () := by
  rw [incomplete_iff]
  decide

theorem other_product_topology_cannot_be_borrowed :
    ¬ IncompleteEndpointModel
      (model .unchecked { topology with product := (10, 1, 3) } (known conflicting)) () := by
  rw [incomplete_iff]
  decide

theorem other_snapshot_topology_cannot_be_borrowed :
    ¬ IncompleteEndpointModel
      (model .unchecked { topology with source := (9, 3, 2) } (known conflicting)) () := by
  rw [incomplete_iff]
  decide

theorem assessment_preserves_positive_result_and_history :
    ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.ok true, audits ++ [⟨55, .ok true⟩]) := rfl

theorem complete_model_is_assessed_using_its_actual_configuration :
    ParserModelAssessment.execute 55 (some topology) .checked
      (evaluate .checked completeEnvironment (some conflicting) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩]) := rfl

theorem pre_parse_abort_does_not_invent_model_use :
    ParserModelAssessment.execute 55 (some topology) .abortBefore
      (evaluate .abortBefore environment (some conflicting) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩]) := rfl

theorem unknown_topology_is_not_an_ordinary_role :
    ParserModelAssessment.execute 55 none .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.error .unknownTopology, audits ++ [⟨55, .error .unknownTopology⟩]) := rfl

theorem unknown_input_is_not_replaced_with_empty_input :
    ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked environment none machine request).2 audits =
      (.error (.sourceUnavailable .unknownInput), audits ++ [⟨55, .error (.sourceUnavailable .unknownInput)⟩]) := rfl

theorem unavailable_parser_is_not_an_equal_default_model :
    ParserModelAssessment.execute 55 (some topology) .unchecked
      (evaluate .unchecked { environment with parsers := none } (some normal) machine request).2 audits =
      (.error (.sourceUnavailable .unknownParsers), audits ++ [⟨55, .error (.sourceUnavailable .unknownParsers)⟩]) := rfl

theorem out_of_scope_topology_is_a_retained_error :
    ParserModelAssessment.execute 55 (some { topology with product := (10, 1, 3) }) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 audits =
      (.error .unboundTopology, audits ++ [⟨55, .error .unboundTopology⟩]) := rfl

theorem a_single_endpoint_does_not_produce_a_safety_certificate :
    ParserModelAssessment.assess (some { topology with source := topology.destination }) .unchecked
      (evaluate .unchecked environment (some normal) machine request).2 = .error .unboundTopology := rfl

end CWE.EndpointModelExamples
