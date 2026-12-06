import VulnologyExamples.DataPropagationExamples

namespace VulnologyTests.Proofs.DataPropagationExamples

theorem case_1475_known_source_is_not_policy : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
admit environment (some incompleteData) request = .ok (known incompleteData) ∧ ¬ (known incompleteData).Complete incompleteData
) :=
CWE.DataPropagationExamples.known_source_is_not_policy

theorem case_1475_partial_function_call_full_result : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .forward environment (some incompleteData) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known incompleteData) (actual incompleteData))
) :=
CWE.DataPropagationExamples.partial_function_call_full_result

theorem case_1475_partial_function_call_is_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
IncompleteDataStatePropagation (model (known incompleteData) (actual incompleteData)) ()
) :=
CWE.DataPropagationExamples.partial_function_call_is_1475

theorem case_1475_component_call_also_has_real_delivery : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .forward environment (some incompleteData) machine componentRequest =
      ({ machine with calls := machine.calls ++ [(componentKey, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := componentKey }
          ⟨some ⟨.control, componentKey, incompleteData⟩, incompleteData, none⟩) ∧
    IncompleteDataStatePropagation
      (model { known incompleteData with key := componentKey } ⟨some ⟨.control, componentKey, incompleteData⟩, incompleteData, none⟩) ()
) :=
CWE.DataPropagationExamples.component_call_also_has_real_delivery

theorem case_1475_partial_state_transition_full_result : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .forward environment (some incompleteData) machine stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(2, 6, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := stateKey } (transition incompleteData))
) :=
CWE.DataPropagationExamples.partial_state_transition_full_result

theorem case_1475_partial_state_transition_is_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
IncompleteDataStatePropagation (model { known incompleteData with key := stateKey } (transition incompleteData)) ()
) :=
CWE.DataPropagationExamples.partial_state_transition_is_1475

theorem case_1475_self_transition_still_consumes_actual_state : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .forward environment (some incompleteData) { machine with phase := 6 } stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(6, 6, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := stateKey } (transition incompleteData)) ∧
    IncompleteDataStatePropagation (model { known incompleteData with key := stateKey } (transition incompleteData)) ()
) :=
CWE.DataPropagationExamples.self_transition_still_consumes_actual_state

theorem case_1475_omission_is_actual_payload_loss : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate (.omit 10) environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known full) (actual incompleteData)) ∧
    IncompleteDataStatePropagation (model (known full) (actual incompleteData)) ()
) :=
CWE.DataPropagationExamples.omission_is_actual_payload_loss

theorem case_1475_field_name_without_needed_value_is_insufficient : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate (.corrupt 10 0) environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, corrupted)], receivedSum := 13 },
        .completed (known full) (actual corrupted)) ∧
    IncompleteDataStatePropagation (model (known full) (actual corrupted)) ()
) :=
CWE.DataPropagationExamples.field_name_without_needed_value_is_insufficient

theorem case_1475_report_cannot_supply_missing_data : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .reportOnly environment (some incompleteData) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known incompleteData) { actual incompleteData with reported := full }) ∧
    IncompleteDataStatePropagation (model (known incompleteData) { actual incompleteData with reported := full }) ()
) :=
CWE.DataPropagationExamples.report_cannot_supply_missing_data

theorem case_1475_checked_partial_source_stops_before_transfer : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked environment (some incompleteData) machine request =
      (machine, .completed (known incompleteData) ⟨none, [], some (.incompleteSource [10])⟩) ∧
    ¬ IncompleteDataStatePropagation
      (model (known incompleteData) ⟨none, [], some (.incompleteSource [10])⟩) ()
) :=
CWE.DataPropagationExamples.checked_partial_source_stops_before_transfer

theorem case_1475_valid_function_call_is_available : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, full)], receivedSum := 20 },
        .completed (known full) (actual full))
) :=
CWE.DataPropagationExamples.valid_function_call_is_available

theorem case_1475_valid_state_transition_is_available : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked environment (some full) machine stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(2, 6, full)], receivedSum := 20 },
        .completed { known full with key := stateKey } (transition full))
) :=
CWE.DataPropagationExamples.valid_state_transition_is_available

theorem case_1475_missing_ordinary_required_data_is_not_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
¬ IncompleteDataStatePropagation (model (known [(10, 7), (30, 9)]) (actual [(10, 7), (30, 9)])) ()
) :=
CWE.DataPropagationExamples.missing_ordinary_required_data_is_not_1475

theorem case_1475_missing_unneeded_critical_data_is_not_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
¬ IncompleteDataStatePropagation (model (known [(10, 7), (20, 3)]) (actual [(10, 7), (20, 3)])) ()
) :=
CWE.DataPropagationExamples.missing_unneeded_critical_data_is_not_1475

theorem case_1475_complete_critical_state_excludes_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
¬ IncompleteDataStatePropagation (model (known full) (actual full)) ()
) :=
CWE.DataPropagationExamples.complete_critical_state_excludes_1475

theorem case_1475_empty_known_source_still_performs_real_call : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .forward environment (some []) machine request =
      ({ machine with calls := machine.calls ++ [(key, [])] }, .completed (known []) (actual [])) ∧
    IncompleteDataStatePropagation (model (known []) (actual [])) ()
) :=
CWE.DataPropagationExamples.empty_known_source_still_performs_real_call

theorem case_1475_abort_before_transfer_is_not_propagation : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .abortBefore environment (some incompleteData) machine request =
      (machine, .completed (known incompleteData) ⟨none, [], some .abortedBeforeTransfer⟩) ∧
    ¬ IncompleteDataStatePropagation (model (known incompleteData) ⟨none, [], some .abortedBeforeTransfer⟩) ()
) :=
CWE.DataPropagationExamples.abort_before_transfer_is_not_propagation

theorem case_1475_abort_after_transfer_retains_delivery_effect_and_defect : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .abortAfter environment (some incompleteData) machine request history =
      (({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
          .completed (known incompleteData) { actual incompleteData with failure := some .receiverFailed }),
        history ++ [⟨55, .completed (some .control) (some .receiverFailed)⟩]) ∧
    IncompleteDataStatePropagation
      (model (known incompleteData) { actual incompleteData with failure := some .receiverFailed }) ()
) :=
CWE.DataPropagationExamples.abort_after_transfer_retains_delivery_effect_and_defect

theorem case_1475_receiver_failure_after_complete_delivery_is_not_1475 : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
¬ IncompleteDataStatePropagation
      (model (known full) { actual full with failure := some .receiverFailed }) ()
) :=
CWE.DataPropagationExamples.receiver_failure_after_complete_delivery_is_not_1475

theorem case_1475_no_calls_cannot_preserve_availability : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
(evaluate .abortBefore environment (some full) machine request).1.calls ≠
      (evaluate .checked environment (some full) machine request).1.calls
) :=
CWE.DataPropagationExamples.no_calls_cannot_preserve_availability

theorem case_1475_zero_is_a_real_provided_value : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked ⟨some [(key, some [(10, some ⟨0, true, true⟩)])]⟩ (some [(10, 0)]) machine request =
      ({ machine with calls := machine.calls ++ [(key, [(10, 0)])] },
        .completed ⟨key, [⟨10, ⟨0, true, true⟩⟩], [(10, 0)]⟩ (actual [(10, 0)]))
) :=
CWE.DataPropagationExamples.zero_is_a_real_provided_value

theorem case_1475_empty_known_contract_does_not_invent_requirements : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked ⟨some [(key, some [])]⟩ (some []) machine request =
      ({ machine with calls := machine.calls ++ [(key, [])] }, .completed ⟨key, [], []⟩ (actual []))
) :=
CWE.DataPropagationExamples.empty_known_contract_does_not_invent_requirements

theorem case_1475_other_receiver_contract_is_independent : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
evaluate .checked ⟨some [(componentKey, some [(10, some ⟨7, false, true⟩)])]⟩ (some [])
      machine componentRequest =
      ({ machine with calls := machine.calls ++ [(componentKey, [])] },
        .completed ⟨componentKey, [⟨10, ⟨7, false, true⟩⟩], []⟩
          ⟨some ⟨.control, componentKey, []⟩, [], none⟩)
) :=
CWE.DataPropagationExamples.other_receiver_contract_is_independent

theorem case_1475_unknown_contracts_are_retained : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨none⟩ (some full) machine request history =
      ((machine, .unavailable .unknownContracts request), history ++ [⟨55, .unavailable .unknownContracts⟩])
) :=
CWE.DataPropagationExamples.unknown_contracts_are_retained

theorem case_1475_other_snapshot_is_not_substituted : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [((9, .function 3, 2), some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩])
) :=
CWE.DataPropagationExamples.other_snapshot_is_not_substituted

theorem case_1475_other_receiver_is_not_substituted : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [(componentKey, some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩])
) :=
CWE.DataPropagationExamples.other_receiver_is_not_substituted

theorem case_1475_other_incarnation_is_not_substituted : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [((10, .function 3, 1), some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩])
) :=
CWE.DataPropagationExamples.other_incarnation_is_not_substituted

theorem case_1475_duplicate_contracts_are_ambiguous : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [(key, some rules), (key, some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .ambiguousContract request), history ++ [⟨55, .unavailable .ambiguousContract⟩])
) :=
CWE.DataPropagationExamples.duplicate_contracts_are_ambiguous

theorem case_1475_unknown_rules_are_not_empty : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [(key, none)]⟩ (some full) machine request history =
      ((machine, .unavailable .unknownRules request), history ++ [⟨55, .unavailable .unknownRules⟩])
) :=
CWE.DataPropagationExamples.unknown_rules_are_not_empty

theorem case_1475_unknown_rule_is_not_noncritical : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [(key, some [(10, none)])]⟩ (some full) machine request history =
      ((machine, .unavailable (.unknownRule 10) request), history ++ [⟨55, .unavailable (.unknownRule 10)⟩])
) :=
CWE.DataPropagationExamples.unknown_rule_is_not_noncritical

theorem case_1475_duplicate_rules_are_ambiguous_even_if_equal : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked ⟨some [(key, some [(10, some critical), (10, some critical)])]⟩
      (some full) machine request history =
      ((machine, .unavailable (.ambiguousRule 10) request), history ++ [⟨55, .unavailable (.ambiguousRule 10)⟩])
) :=
CWE.DataPropagationExamples.duplicate_rules_are_ambiguous_even_if_equal

theorem case_1475_unknown_source_is_not_empty : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .forward environment none machine request history =
      ((machine, .unavailable .unknownSource request), history ++ [⟨55, .unavailable .unknownSource⟩])
) :=
CWE.DataPropagationExamples.unknown_source_is_not_empty

theorem case_1475_duplicate_source_fields_remain_ambiguous : (
open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime CWE.DataPropagationInterpretation CWE.DataPropagationExamples in
∀ history,
execute .checked environment (some [(10, 7), (10, 7)]) machine request history =
      ((machine, .unavailable (.ambiguousSourceField 10) request),
        history ++ [⟨55, .unavailable (.ambiguousSourceField 10)⟩])
) :=
CWE.DataPropagationExamples.duplicate_source_fields_remain_ambiguous

theorem case_1475_checked_all_inputs_exclude_1475 : (
∀ environment source machine request known observation, (CWE.DataPropagationRuntime.evaluate .checked environment source machine request).2 = .completed known observation → ¬ CWE.IncompleteDataStatePropagation (CWE.DataPropagationInterpretation.model known observation) ()
) :=
CWE.DataPropagationInterpretation.checked_execution_excludes_1475

theorem case_1475_checked_complete_execution : (
∀ environment source machine request known, CWE.DataPropagationInput.admit environment source request = .ok known → known.Complete known.source → CWE.DataPropagationRuntime.evaluate .checked environment source machine request = CWE.DataPropagationRuntime.receive machine known known.source known.source false
) :=
CWE.DataPropagationInterpretation.checked_complete_execution

theorem case_1475_checked_call_all_inputs_available : (
∀ environment source machine request known target, CWE.DataPropagationInput.admit environment source request = .ok known → known.Complete known.source → (known.key.2.1 = .component target ∨ known.key.2.1 = .function target) → (CWE.DataPropagationRuntime.evaluate .checked environment source machine request).1.calls = machine.calls ++ [(known.key, known.source)]
) :=
CWE.DataPropagationInterpretation.checked_call_preserves_availability

theorem case_1475_checked_transition_all_inputs_available : (
∀ environment source machine request known phase, CWE.DataPropagationInput.admit environment source request = .ok known → known.Complete known.source → known.key.2.1 = .state phase → (CWE.DataPropagationRuntime.evaluate .checked environment source machine request).1.phase = phase ∧ (CWE.DataPropagationRuntime.evaluate .checked environment source machine request).1.transitions = machine.transitions ++ [(machine.phase, phase, known.source)]
) :=
CWE.DataPropagationInterpretation.checked_transition_preserves_availability

theorem case_1475_receipt_defect_iff_incomplete_critical_state : (
∀ known kind payload report failure, CWE.IncompleteDataStatePropagation (CWE.DataPropagationInterpretation.model known ⟨some ⟨kind, known.key, payload⟩, report, failure⟩) () ↔ ¬ known.Complete payload
) :=
CWE.DataPropagationInterpretation.receipt_defect_iff

theorem case_1475_all_results_retain_audit_history : (
∀ program environment source machine request history, (CWE.DataPropagationRuntime.execute program environment source machine request history).2 = history ++ [⟨request.occurrence, CWE.DataPropagationRuntime.summarize (CWE.DataPropagationRuntime.evaluate program environment source machine request)⟩]
) :=
CWE.DataPropagationRuntime.audit_preserves_history

theorem case_1475_admission_errors_retain_evidence : (
∀ program environment source machine request failure history, CWE.DataPropagationInput.admit environment source request = .error failure → CWE.DataPropagationRuntime.execute program environment source machine request history = ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.DataPropagationInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.DataPropagationExamples
