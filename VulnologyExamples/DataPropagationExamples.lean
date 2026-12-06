import Vulnology.CWE.DataPropagationInterpretation

namespace CWE.DataPropagationExamples

open DataPropagationInput DataPropagationRuntime DataPropagationInterpretation

abbrev key : Key := (10, .function 3, 2)
abbrev componentKey : Key := (10, .component 4, 2)
abbrev stateKey : Key := (10, .state 6, 2)
abbrev oldKey : Key := (9, .function 8, 1)
abbrev critical : Rule := ⟨7, true, true⟩
abbrev ordinary : Rule := ⟨3, true, false⟩
abbrev unneeded : Rule := ⟨9, false, true⟩
abbrev rules : List (Nat × Option Rule) := [(10, some critical), (20, some ordinary), (30, some unneeded)]
abbrev requirements : List Item := [⟨10, critical⟩, ⟨20, ordinary⟩, ⟨30, unneeded⟩]
abbrev environment : Environment :=
  ⟨some [(key, some rules), (componentKey, some rules), (stateKey, some rules)]⟩
abbrev request : Request := ⟨55, 10, .function 3, 2⟩
abbrev componentRequest : Request := { request with receiver := .component 4 }
abbrev stateRequest : Request := { request with receiver := .state 6 }
abbrev full : List Cell := [(10, 7), (20, 3), (30, 9)]
abbrev incompleteData : List Cell := [(20, 3), (30, 9)]
abbrev corrupted : List Cell := [(10, 0), (20, 3), (30, 9)]
abbrev known (source : List Cell) : Known := ⟨key, requirements, source⟩
abbrev machine : Machine := ⟨2, [(oldKey, [(99, 1)])], [(0, 2, [(99, 1)])], 1⟩
abbrev actual (payload : List Cell) : Observation := ⟨some ⟨.control, key, payload⟩, payload, none⟩
abbrev transition (payload : List Cell) : Observation := ⟨some ⟨.transition, stateKey, payload⟩, payload, none⟩

theorem known_source_is_not_policy :
    admit environment (some incompleteData) request = .ok (known incompleteData) ∧ ¬ (known incompleteData).Complete incompleteData :=
  ⟨rfl, by decide⟩

theorem partial_function_call_full_result :
    evaluate .forward environment (some incompleteData) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known incompleteData) (actual incompleteData)) := rfl

theorem partial_function_call_is_1475 :
    IncompleteDataStatePropagation (model (known incompleteData) (actual incompleteData)) () := by
  rw [receipt_defect_iff]
  decide

theorem component_call_also_has_real_delivery :
    evaluate .forward environment (some incompleteData) machine componentRequest =
      ({ machine with calls := machine.calls ++ [(componentKey, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := componentKey }
          ⟨some ⟨.control, componentKey, incompleteData⟩, incompleteData, none⟩) ∧
    IncompleteDataStatePropagation
      (model { known incompleteData with key := componentKey } ⟨some ⟨.control, componentKey, incompleteData⟩, incompleteData, none⟩) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem partial_state_transition_full_result :
    evaluate .forward environment (some incompleteData) machine stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(2, 6, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := stateKey } (transition incompleteData)) := rfl

theorem partial_state_transition_is_1475 :
    IncompleteDataStatePropagation (model { known incompleteData with key := stateKey } (transition incompleteData)) () := by
  rw [receipt_defect_iff]
  decide

theorem self_transition_still_consumes_actual_state :
    evaluate .forward environment (some incompleteData) { machine with phase := 6 } stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(6, 6, incompleteData)], receivedSum := 13 },
        .completed { known incompleteData with key := stateKey } (transition incompleteData)) ∧
    IncompleteDataStatePropagation (model { known incompleteData with key := stateKey } (transition incompleteData)) () :=
  ⟨rfl, partial_state_transition_is_1475⟩

theorem omission_is_actual_payload_loss :
    evaluate (.omit 10) environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known full) (actual incompleteData)) ∧
    IncompleteDataStatePropagation (model (known full) (actual incompleteData)) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem field_name_without_needed_value_is_insufficient :
    evaluate (.corrupt 10 0) environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, corrupted)], receivedSum := 13 },
        .completed (known full) (actual corrupted)) ∧
    IncompleteDataStatePropagation (model (known full) (actual corrupted)) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem report_cannot_supply_missing_data :
    evaluate .reportOnly environment (some incompleteData) machine request =
      ({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
        .completed (known incompleteData) { actual incompleteData with reported := full }) ∧
    IncompleteDataStatePropagation (model (known incompleteData) { actual incompleteData with reported := full }) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem checked_partial_source_stops_before_transfer :
    evaluate .checked environment (some incompleteData) machine request =
      (machine, .completed (known incompleteData) ⟨none, [], some (.incompleteSource [10])⟩) ∧
    ¬ IncompleteDataStatePropagation
      (model (known incompleteData) ⟨none, [], some (.incompleteSource [10])⟩) () :=
  ⟨rfl, no_receipt_excludes_1475 _ _ _⟩

theorem valid_function_call_is_available :
    evaluate .checked environment (some full) machine request =
      ({ machine with calls := machine.calls ++ [(key, full)], receivedSum := 20 },
        .completed (known full) (actual full)) := rfl

theorem valid_state_transition_is_available :
    evaluate .checked environment (some full) machine stateRequest =
      ({ machine with phase := 6, transitions := machine.transitions ++ [(2, 6, full)], receivedSum := 20 },
        .completed { known full with key := stateKey } (transition full)) := rfl

theorem missing_ordinary_required_data_is_not_1475 :
    ¬ IncompleteDataStatePropagation (model (known [(10, 7), (30, 9)]) (actual [(10, 7), (30, 9)])) () := by
  rw [receipt_defect_iff]
  exact fun incomplete => incomplete (by decide)

theorem missing_unneeded_critical_data_is_not_1475 :
    ¬ IncompleteDataStatePropagation (model (known [(10, 7), (20, 3)]) (actual [(10, 7), (20, 3)])) () := by
  rw [receipt_defect_iff]
  exact fun incomplete => incomplete (by decide)

theorem complete_critical_state_excludes_1475 :
    ¬ IncompleteDataStatePropagation (model (known full) (actual full)) () := by
  rw [receipt_defect_iff]
  exact fun incomplete => incomplete (by decide)

theorem empty_known_source_still_performs_real_call :
    evaluate .forward environment (some []) machine request =
      ({ machine with calls := machine.calls ++ [(key, [])] }, .completed (known []) (actual [])) ∧
    IncompleteDataStatePropagation (model (known []) (actual [])) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem abort_before_transfer_is_not_propagation :
    evaluate .abortBefore environment (some incompleteData) machine request =
      (machine, .completed (known incompleteData) ⟨none, [], some .abortedBeforeTransfer⟩) ∧
    ¬ IncompleteDataStatePropagation (model (known incompleteData) ⟨none, [], some .abortedBeforeTransfer⟩) () :=
  ⟨rfl, no_receipt_excludes_1475 _ _ _⟩

theorem abort_after_transfer_retains_delivery_effect_and_defect (history) :
    execute .abortAfter environment (some incompleteData) machine request history =
      (({ machine with calls := machine.calls ++ [(key, incompleteData)], receivedSum := 13 },
          .completed (known incompleteData) { actual incompleteData with failure := some .receiverFailed }),
        history ++ [⟨55, .completed (some .control) (some .receiverFailed)⟩]) ∧
    IncompleteDataStatePropagation
      (model (known incompleteData) { actual incompleteData with failure := some .receiverFailed }) () := by
  refine ⟨rfl, ?_⟩
  rw [receipt_defect_iff]
  decide

theorem receiver_failure_after_complete_delivery_is_not_1475 :
    ¬ IncompleteDataStatePropagation
      (model (known full) { actual full with failure := some .receiverFailed }) () := by
  rw [receipt_defect_iff]
  exact fun incomplete => incomplete (by decide)

theorem no_calls_cannot_preserve_availability :
    (evaluate .abortBefore environment (some full) machine request).1.calls ≠
      (evaluate .checked environment (some full) machine request).1.calls := by decide

theorem zero_is_a_real_provided_value :
    evaluate .checked ⟨some [(key, some [(10, some ⟨0, true, true⟩)])]⟩ (some [(10, 0)]) machine request =
      ({ machine with calls := machine.calls ++ [(key, [(10, 0)])] },
        .completed ⟨key, [⟨10, ⟨0, true, true⟩⟩], [(10, 0)]⟩ (actual [(10, 0)])) := rfl

theorem empty_known_contract_does_not_invent_requirements :
    evaluate .checked ⟨some [(key, some [])]⟩ (some []) machine request =
      ({ machine with calls := machine.calls ++ [(key, [])] }, .completed ⟨key, [], []⟩ (actual [])) := rfl

theorem other_receiver_contract_is_independent :
    evaluate .checked ⟨some [(componentKey, some [(10, some ⟨7, false, true⟩)])]⟩ (some [])
      machine componentRequest =
      ({ machine with calls := machine.calls ++ [(componentKey, [])] },
        .completed ⟨componentKey, [⟨10, ⟨7, false, true⟩⟩], []⟩
          ⟨some ⟨.control, componentKey, []⟩, [], none⟩) := rfl

theorem unknown_contracts_are_retained (history) :
    execute .checked ⟨none⟩ (some full) machine request history =
      ((machine, .unavailable .unknownContracts request), history ++ [⟨55, .unavailable .unknownContracts⟩]) := rfl

theorem other_snapshot_is_not_substituted (history) :
    execute .checked ⟨some [((9, .function 3, 2), some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩]) := rfl

theorem other_receiver_is_not_substituted (history) :
    execute .checked ⟨some [(componentKey, some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩]) := rfl

theorem other_incarnation_is_not_substituted (history) :
    execute .checked ⟨some [((10, .function 3, 1), some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .missingContract request), history ++ [⟨55, .unavailable .missingContract⟩]) := rfl

theorem duplicate_contracts_are_ambiguous (history) :
    execute .checked ⟨some [(key, some rules), (key, some rules)]⟩ (some full) machine request history =
      ((machine, .unavailable .ambiguousContract request), history ++ [⟨55, .unavailable .ambiguousContract⟩]) := rfl

theorem unknown_rules_are_not_empty (history) :
    execute .checked ⟨some [(key, none)]⟩ (some full) machine request history =
      ((machine, .unavailable .unknownRules request), history ++ [⟨55, .unavailable .unknownRules⟩]) := rfl

theorem unknown_rule_is_not_noncritical (history) :
    execute .checked ⟨some [(key, some [(10, none)])]⟩ (some full) machine request history =
      ((machine, .unavailable (.unknownRule 10) request), history ++ [⟨55, .unavailable (.unknownRule 10)⟩]) := rfl

theorem duplicate_rules_are_ambiguous_even_if_equal (history) :
    execute .checked ⟨some [(key, some [(10, some critical), (10, some critical)])]⟩
      (some full) machine request history =
      ((machine, .unavailable (.ambiguousRule 10) request), history ++ [⟨55, .unavailable (.ambiguousRule 10)⟩]) := rfl

theorem unknown_source_is_not_empty (history) :
    execute .forward environment none machine request history =
      ((machine, .unavailable .unknownSource request), history ++ [⟨55, .unavailable .unknownSource⟩]) := rfl

theorem duplicate_source_fields_remain_ambiguous (history) :
    execute .checked environment (some [(10, 7), (10, 7)]) machine request history =
      ((machine, .unavailable (.ambiguousSourceField 10) request),
        history ++ [⟨55, .unavailable (.ambiguousSourceField 10)⟩]) := rfl

end CWE.DataPropagationExamples
