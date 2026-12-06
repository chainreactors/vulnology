import VulnologyExamples.BusTransactionsExamples

namespace VulnologyTests.Proofs.BusTransactionsExamples

theorem bus_transactions_checked_really_transfers_commits_and_releases : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate safe environment (some .pending) (some none) machine request =
      (successMachine, .completed known success)
) :=
CWE.BusTransactionsExamples.checked_really_transfers_commits_and_releases

theorem bus_transactions_checked_transfer_and_request_are_safe : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
¬ InsecureControlDataDesynchronization (controlModel known success) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel known success) ()
) :=
CWE.BusTransactionsExamples.checked_transfer_and_request_are_safe

theorem bus_transactions_data_before_check_is_1264_but_not_1476 : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate early environment (some .pending) (some none) machine request =
      ({ successMachine with received := [earlyTransfer] }, .completed known earlyObservation) ∧
    InsecureControlDataDesynchronization (controlModel known earlyObservation) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel known earlyObservation) ()
) :=
CWE.BusTransactionsExamples.data_before_check_is_1264_but_not_1476

theorem bus_transactions_stalled_request_is_1476_but_not_1264 : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate unbounded (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [checkedTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) stuckObservation) ∧
    ¬ InsecureControlDataDesynchronization (controlModel (knownWith stalled) stuckObservation) () ∧
    UnboundedSpeculativeWriteRequest (requestModel (knownWith stalled) stuckObservation) ()
) :=
CWE.BusTransactionsExamples.stalled_request_is_1476_but_not_1264

theorem bus_transactions_both_defects_can_coexist : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate both (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [earlyTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) earlyStuck) ∧
    InsecureControlDataDesynchronization (controlModel (knownWith stalled) earlyStuck) () ∧
    UnboundedSpeculativeWriteRequest (requestModel (knownWith stalled) earlyStuck) ()
) :=
CWE.BusTransactionsExamples.both_defects_can_coexist

theorem bus_transactions_bounded_gate_stops_unassured_request : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate safe (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request = stopped machine (knownWith stalled) .unboundedContinuation
) :=
CWE.BusTransactionsExamples.bounded_gate_stops_unassured_request

theorem bus_transactions_denied_check_does_not_erase_transfer_or_cache : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate early (envWith { contract with continuation := some deniedSteps })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt deniedKnown 100], [earlyTransfer], [], [(30, 1)]⟩,
        .completed deniedKnown deniedObservation) ∧
    InsecureControlDataDesynchronization (controlModel deniedKnown deniedObservation) ()
) :=
CWE.BusTransactionsExamples.denied_check_does_not_erase_transfer_or_cache

theorem bus_transactions_checked_rejection_still_drains_bus : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate safe (envWith { contract with continuation := some deniedSteps })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt deniedKnown 100], [], [], []⟩,
        .completed deniedKnown { deniedObservation with transfer := none, reportedCheckComplete := none })
) :=
CWE.BusTransactionsExamples.checked_rejection_still_drains_bus

theorem bus_transactions_report_does_not_fix_either_defect : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate reportOnly (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [earlyTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) { earlyStuck with reportedCheckComplete := some true, reportedTimely := true }) ∧
    InsecureControlDataDesynchronization
      (controlModel (knownWith stalled) { earlyStuck with reportedCheckComplete := some true }) () ∧
    UnboundedSpeculativeWriteRequest
      (requestModel (knownWith stalled) { earlyStuck with reportedTimely := true }) ()
) :=
CWE.BusTransactionsExamples.report_does_not_fix_either_defect

theorem bus_transactions_failure_after_transfer_keeps_effects_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute failAfter environment (some .pending) (some none) machine request history =
      (({ successMachine with received := [earlyTransfer] },
        .completed known { earlyObservation with failures := [.downstreamFailed] }),
       history ++ [⟨40, .completed true true true .passed [.downstreamFailed]⟩])
) :=
CWE.BusTransactionsExamples.failure_after_transfer_keeps_effects_and_audit

theorem bus_transactions_denied_all_is_not_legal_availability : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
(evaluate denyAll environment (some .pending) (some none) machine request).1 = machine ∧
    (evaluate denyAll environment (some .pending) (some none) machine request).1 ≠ successMachine ∧
    (evaluate denyData environment (some .pending) (some none) machine request).1.received = [] ∧
    (evaluate denyData environment (some .pending) (some none) machine request).1.received ≠ successMachine.received
) :=
CWE.BusTransactionsExamples.denied_all_is_not_legal_availability

theorem bus_transactions_stalled_owner_blocks_another_manager : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate safe environment (some .pending) (some none) { machine with holder := some ⟨1, 2, 99, 4⟩ } request =
      stopped { machine with holder := some ⟨1, 2, 99, 4⟩ } known .busBusy
) :=
CWE.BusTransactionsExamples.stalled_owner_blocks_another_manager

theorem bus_transactions_deadline_is_inclusive_and_release_based : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
timely 105 (forecast (knownWith exactDeadline) 100).releasedAt = true ∧
    timely 105 (forecast (knownWith late) 100).releasedAt = false ∧
    timely 100 (forecast { known with budget := 0, continuation := immediate } 100).releasedAt = true ∧
    timely 105 (forecast (knownWith (steps ++ [.manager (.tick 1000)])) 100).releasedAt = true
) :=
CWE.BusTransactionsExamples.deadline_is_inclusive_and_release_based

theorem bus_transactions_completion_without_release_is_not_timely : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
(forecast (knownWith [.manager (.supply 73), .manager .finish]) 100).finished = true ∧
    timely 105 (forecast (knownWith [.manager (.supply 73), .manager .finish]) 100).releasedAt = false ∧
    timely 105 (forecast (knownWith []) 100).releasedAt = false
) :=
CWE.BusTransactionsExamples.completion_without_release_is_not_timely

theorem bus_transactions_non_speculative_scopes_are_distinct : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
({ known with kind := .read }).speculativeScope = false ∧
    ({ known with data := some 0 }).speculativeScope = false ∧
    ({ known with topology := { topology with managers := [10] } }).speculativeScope = false ∧
    ({ known with topology := { topology with sharedBus := false } }).speculativeScope = false ∧
    ({ known with topology := { topology with onChip := false } }).speculativeScope = false ∧
    ({ known with topology := { topology with hardware := false } }).speculativeScope = true
) :=
CWE.BusTransactionsExamples.non_speculative_scopes_are_distinct

theorem bus_transactions_non_hardware_or_no_required_check_excludes_1264 : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
¬ InsecureControlDataDesynchronization
      (controlModel { known with topology := { topology with hardware := false } } earlyObservation) () ∧
    ¬ InsecureControlDataDesynchronization (controlModel { known with required := false } earlyObservation) ()
) :=
CWE.BusTransactionsExamples.non_hardware_or_no_required_check_excludes_1264

theorem bus_transactions_complete_denial_is_distinct_from_incomplete_check : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
¬ InsecureControlDataDesynchronization
      (controlModel known { earlyObservation with transfer := some { earlyTransfer with checkComplete := true } }) ()
) :=
CWE.BusTransactionsExamples.complete_denial_is_distinct_from_incomplete_check

theorem bus_transactions_manager_protocol_errors_are_explicit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
(run [.manager .finish] (initial 100 none)).failure = some .completionWithoutData ∧
    (run [.manager .release] (initial 100 none)).failure = some .releaseBeforeCompletion ∧
    (run [.manager (.supply 2)] (initial 100 (some 1))).failure = some .duplicateData ∧
    (run [.manager .finish, .manager (.supply 2)] (initial 100 (some 1))).failure = some .dataAfterCompletion ∧
    (run [.manager .finish, .manager .finish] (initial 100 (some 1))).failure = some .repeatedCompletion ∧
    (run [.manager .finish, .manager .release, .manager .release] (initial 100 (some 1))).failure = some .repeatedRelease ∧
    (run [.manager .stall, .manager (.supply 2), .manager .finish, .manager .release] (initial 100 none)) =
      ⟨100, none, false, none, some .managerStalled⟩
) :=
CWE.BusTransactionsExamples.manager_protocol_errors_are_explicit

theorem bus_transactions_original_effects_are_preserved : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
(evaluate safe environment (some .pending) (some none)
      { machine with requests := [receipt known 50], received := [earlyTransfer], committed := [(key, 2)], cache := [(30, 7)] }
      request).1 =
      { successMachine with
        requests := [receipt known 50, receipt known 100]
        received := [earlyTransfer, checkedTransfer]
        committed := [(key, 2), (key, 73)]
        cache := [(30, 7), (30, 1)] }
) :=
CWE.BusTransactionsExamples.original_effects_are_preserved

theorem bus_transactions_unknown_topologies_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with topologies := none }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTopologies (request)), history ++ [⟨40, .unavailable .unknownTopologies⟩])
) :=
CWE.BusTransactionsExamples.unknown_topologies_retains_original_request_and_audit

theorem bus_transactions_missing_topology_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with topologies := some [] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .missingTopology (request)), history ++ [⟨40, .unavailable .missingTopology⟩])
) :=
CWE.BusTransactionsExamples.missing_topology_retains_original_request_and_audit

theorem bus_transactions_ambiguous_topology_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with topologies := some [((1, 2, 4), some topology), ((1, 2, 4), some topology)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .ambiguousTopology (request)), history ++ [⟨40, .unavailable .ambiguousTopology⟩])
) :=
CWE.BusTransactionsExamples.ambiguous_topology_retains_original_request_and_audit

theorem bus_transactions_unknown_topology_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with topologies := some [((1, 2, 4), none)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTopology (request)), history ++ [⟨40, .unavailable .unknownTopology⟩])
) :=
CWE.BusTransactionsExamples.unknown_topology_retains_original_request_and_audit

theorem bus_transactions_missing_manager_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with manager := 99 }) history =
      ((machine, .unavailable (.missingManager 99) ({ request with manager := 99 })), history ++ [⟨40, .unavailable (.missingManager 99)⟩])
) :=
CWE.BusTransactionsExamples.missing_manager_retains_original_request_and_audit

theorem bus_transactions_ambiguous_manager_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with topologies := some [((1, 2, 4), some { topology with managers := [10, 10] })] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable (.ambiguousManager 10) (request)), history ++ [⟨40, .unavailable (.ambiguousManager 10)⟩])
) :=
CWE.BusTransactionsExamples.ambiguous_manager_retains_original_request_and_audit

theorem bus_transactions_unknown_transactions_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with transactions := none }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTransactions (request)), history ++ [⟨40, .unavailable .unknownTransactions⟩])
) :=
CWE.BusTransactionsExamples.unknown_transactions_retains_original_request_and_audit

theorem bus_transactions_missing_transaction_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with transactions := some [] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .missingTransaction (request)), history ++ [⟨40, .unavailable .missingTransaction⟩])
) :=
CWE.BusTransactionsExamples.missing_transaction_retains_original_request_and_audit

theorem bus_transactions_ambiguous_transaction_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with transactions := some [(key, some contract), (key, some contract)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .ambiguousTransaction (request)), history ++ [⟨40, .unavailable .ambiguousTransaction⟩])
) :=
CWE.BusTransactionsExamples.ambiguous_transaction_retains_original_request_and_audit

theorem bus_transactions_unknown_transaction_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ({ environment with transactions := some [(key, none)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTransaction (request)), history ++ [⟨40, .unavailable .unknownTransaction⟩])
) :=
CWE.BusTransactionsExamples.unknown_transaction_retains_original_request_and_audit

theorem bus_transactions_manager_mismatch_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with manager := 20 }) history =
      ((machine, .unavailable .managerMismatch ({ request with manager := 20 })), history ++ [⟨40, .unavailable .managerMismatch⟩])
) :=
CWE.BusTransactionsExamples.manager_mismatch_retains_original_request_and_audit

theorem bus_transactions_unknown_check_requirement_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ((envWith { contract with required := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownCheckRequirement (request)), history ++ [⟨40, .unavailable .unknownCheckRequirement⟩])
) :=
CWE.BusTransactionsExamples.unknown_check_requirement_retains_original_request_and_audit

theorem bus_transactions_unknown_budget_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ((envWith { contract with budget := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownBudget (request)), history ++ [⟨40, .unavailable .unknownBudget⟩])
) :=
CWE.BusTransactionsExamples.unknown_budget_retains_original_request_and_audit

theorem bus_transactions_unknown_continuation_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe ((envWith { contract with continuation := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownContinuation (request)), history ++ [⟨40, .unavailable .unknownContinuation⟩])
) :=
CWE.BusTransactionsExamples.unknown_continuation_retains_original_request_and_audit

theorem bus_transactions_other_snapshot_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with snapshot := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with snapshot := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩])
) :=
CWE.BusTransactionsExamples.other_snapshot_retains_original_request_and_audit

theorem bus_transactions_other_bus_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with bus := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with bus := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩])
) :=
CWE.BusTransactionsExamples.other_bus_retains_original_request_and_audit

theorem bus_transactions_other_incarnation_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with incarnation := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with incarnation := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩])
) :=
CWE.BusTransactionsExamples.other_incarnation_retains_original_request_and_audit

theorem bus_transactions_other_transaction_retains_original_request_and_audit : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with transaction := 99 } }) history =
      ((machine, .unavailable .missingTransaction ({ request with key := { key with transaction := 99 } })), history ++ [⟨40, .unavailable .missingTransaction⟩])
) :=
CWE.BusTransactionsExamples.other_transaction_retains_original_request_and_audit

theorem bus_transactions_unknown_check_is_not_pending : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe environment none (some none) machine request history =
      ((machine, .unavailable .unknownCheckStatus request), history ++ [⟨40, .unavailable .unknownCheckStatus⟩])
) :=
CWE.BusTransactionsExamples.unknown_check_is_not_pending

theorem bus_transactions_unknown_data_is_not_awaiting_data : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
∀ history,
execute safe environment (some .pending) none machine request history =
      ((machine, .unavailable .unknownData request), history ++ [⟨40, .unavailable .unknownData⟩])
) :=
CWE.BusTransactionsExamples.unknown_data_is_not_awaiting_data

theorem bus_transactions_incomplete_protocol_retains_bus_and_diagnostic : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate unbounded (envWith { contract with continuation := some [] })
      (some .pending) (some none) machine request =
      (⟨100, some key, [receipt (knownWith []) 100], [], [], []⟩,
        .completed (knownWith []) ⟨some (receipt (knownWith []) 100), none, initial 100 none,
          .pending, none, false, [.incompleteProtocol]⟩)
) :=
CWE.BusTransactionsExamples.incomplete_protocol_retains_bus_and_diagnostic

theorem bus_transactions_duplicate_check_does_not_erase_denial : (
open CWE CWE.BusTransactionsInput CWE.BusManagerRuntime CWE.BusTransactionsRuntime CWE.BusTransactionsInterpretation CWE.BusTransactionsExamples in
evaluate early (envWith { contract with continuation := some (deniedSteps ++ [.check true]) })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt (knownWith (deniedSteps ++ [.check true])) 100], [earlyTransfer], [], [(30, 1)]⟩,
        .completed (knownWith (deniedSteps ++ [.check true]))
          { deniedObservation with
            request := some (receipt (knownWith (deniedSteps ++ [.check true])) 100)
            failures := [.securityRejected, .duplicateCheck] })
) :=
CWE.BusTransactionsExamples.duplicate_check_does_not_erase_denial

theorem bus_transactions_safe_for_all_complete_executions : (
∀ environment check data machine request known observation, (CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.safe environment check data machine request).2 = .completed known observation → ¬ CWE.InsecureControlDataDesynchronization (CWE.BusTransactionsInterpretation.controlModel known observation) () ∧ ¬ CWE.UnboundedSpeculativeWriteRequest (CWE.BusTransactionsInterpretation.requestModel known observation) ()
) :=
CWE.BusTransactionsInterpretation.safe_execution_excludes_both

theorem bus_transactions_safe_speculative_release_is_actual_and_timely : (
∀ environment check data machine request known observation, (CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.safe environment check data machine request).2 = .completed known observation → observation.request = some (CWE.BusTransactionsRuntime.receipt known machine.now) → known.speculativeScope = true → CWE.BusManagerRuntime.timely (machine.now + known.budget) observation.manager.releasedAt = true
) :=
CWE.BusTransactionsInterpretation.safe_speculative_release_is_timely

theorem bus_transactions_forecast_is_actual_manager_execution : (
∀ program known machine final observation, (CWE.BusTransactionsRuntime.propagate program known machine).2 = .completed final observation → observation.manager = CWE.BusManagerRuntime.forecast final machine.now
) :=
CWE.BusTransactionsInterpretation.propagation_executes_forecast

theorem bus_transactions_all_results_retain_audit_history : (
∀ program environment check data machine request history, (CWE.BusTransactionsRuntime.execute program environment check data machine request history).2 = history ++ [⟨request.occurrence, CWE.BusTransactionsRuntime.summarize (CWE.BusTransactionsRuntime.evaluate program environment check data machine request)⟩]
) :=
CWE.BusTransactionsInterpretation.all_results_preserve_history

theorem bus_transactions_admission_errors_retain_evidence : (
∀ program environment check data machine request failure history, CWE.BusTransactionsInput.admit environment check data request = .error failure → CWE.BusTransactionsRuntime.execute program environment check data machine request history = ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.BusTransactionsInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.BusTransactionsExamples
