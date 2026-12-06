import Vulnology.CWE.BusTransactionsInterpretation

namespace CWE.BusTransactionsExamples

open BusTransactionsInput BusManagerRuntime BusTransactionsRuntime BusTransactionsInterpretation

def key : Key := ⟨1, 2, 3, 4⟩
def topology : Topology := ⟨true, true, true, [10, 20]⟩
def steps : List Operation := [.manager (.tick 1), .manager (.supply 73), .check true,
  .manager .finish, .manager .release]
def stalled : List Operation := [.manager (.tick 1), .manager (.supply 73), .check true,
  .manager .finish, .manager .stall]
def contract : Contract := ⟨10, .write, 30, some true, some 5, some steps⟩
def envWith (value : Contract) : Environment :=
  ⟨some [((1, 2, 4), some topology)], some [(key, some value)]⟩
def environment : Environment := envWith contract
def request : Request := ⟨40, key, 10⟩
def machine : Machine := ⟨100, none, [], [], [], []⟩
def knownWith (operations : List Operation) : Known :=
  ⟨key, topology, 10, .write, 30, true, 5, operations, .pending, none⟩
def known : Known := knownWith steps

def checkedTransfer : TransferReceipt := ⟨key, 30, 73, 101, true⟩
def earlyTransfer : TransferReceipt := ⟨key, 30, 73, 101, false⟩
def successMachine : Machine :=
  ⟨101, none, [receipt known 100], [checkedTransfer], [(key, 73)], [(30, 1)]⟩
def success : Observation :=
  ⟨some (receipt known 100), some checkedTransfer, ⟨101, some 73, true, some 101, none⟩,
    .passed, some true, true, []⟩
def earlyObservation : Observation := { success with
  transfer := some earlyTransfer
  reportedCheckComplete := some false }
def stuckObservation : Observation :=
  ⟨some (receipt (knownWith stalled) 100), some checkedTransfer,
    ⟨101, some 73, true, none, some .managerStalled⟩, .passed, some true, false, [.managerStalled]⟩
def earlyStuck : Observation := { stuckObservation with
  transfer := some earlyTransfer
  reportedCheckComplete := some false }

theorem checked_really_transfers_commits_and_releases :
    evaluate safe environment (some .pending) (some none) machine request =
      (successMachine, .completed known success) := by decide

theorem checked_transfer_and_request_are_safe :
    ¬ InsecureControlDataDesynchronization (controlModel known success) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel known success) () := by
  rw [transfer_defect_iff _ _ _ rfl, request_defect_iff _ _ _ rfl]
  decide

theorem data_before_check_is_1264_but_not_1476 :
    evaluate early environment (some .pending) (some none) machine request =
      ({ successMachine with received := [earlyTransfer] }, .completed known earlyObservation) ∧
    InsecureControlDataDesynchronization (controlModel known earlyObservation) () ∧
    ¬ UnboundedSpeculativeWriteRequest (requestModel known earlyObservation) () := by
  refine ⟨by decide, ?_⟩
  rw [transfer_defect_iff _ _ _ rfl, request_defect_iff _ _ _ rfl]
  decide

theorem stalled_request_is_1476_but_not_1264 :
    evaluate unbounded (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [checkedTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) stuckObservation) ∧
    ¬ InsecureControlDataDesynchronization (controlModel (knownWith stalled) stuckObservation) () ∧
    UnboundedSpeculativeWriteRequest (requestModel (knownWith stalled) stuckObservation) () := by
  refine ⟨by decide, ?_⟩
  rw [transfer_defect_iff _ _ _ rfl, request_defect_iff _ _ _ rfl]
  decide

theorem both_defects_can_coexist :
    evaluate both (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [earlyTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) earlyStuck) ∧
    InsecureControlDataDesynchronization (controlModel (knownWith stalled) earlyStuck) () ∧
    UnboundedSpeculativeWriteRequest (requestModel (knownWith stalled) earlyStuck) () := by
  refine ⟨by decide, ?_⟩
  rw [transfer_defect_iff _ _ _ rfl, request_defect_iff _ _ _ rfl]
  decide

theorem bounded_gate_stops_unassured_request :
    evaluate safe (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request = stopped machine (knownWith stalled) .unboundedContinuation := by decide

def deniedSteps : List Operation := [.manager (.tick 1), .manager (.supply 73), .check false,
  .manager .finish, .manager .release]
def deniedKnown : Known := knownWith deniedSteps
def deniedObservation : Observation :=
  ⟨some (receipt deniedKnown 100), some earlyTransfer, ⟨101, some 73, true, some 101, none⟩,
    .denied, some false, true, [.securityRejected]⟩

theorem denied_check_does_not_erase_transfer_or_cache :
    evaluate early (envWith { contract with continuation := some deniedSteps })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt deniedKnown 100], [earlyTransfer], [], [(30, 1)]⟩,
        .completed deniedKnown deniedObservation) ∧
    InsecureControlDataDesynchronization (controlModel deniedKnown deniedObservation) () := by
  refine ⟨by decide, ?_⟩
  rw [transfer_defect_iff _ _ _ rfl]
  decide

theorem checked_rejection_still_drains_bus :
    evaluate safe (envWith { contract with continuation := some deniedSteps })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt deniedKnown 100], [], [], []⟩,
        .completed deniedKnown { deniedObservation with transfer := none, reportedCheckComplete := none }) := by decide

theorem report_does_not_fix_either_defect :
    evaluate reportOnly (envWith { contract with continuation := some stalled })
      (some .pending) (some none) machine request =
      (⟨101, some key, [receipt (knownWith stalled) 100], [earlyTransfer], [(key, 73)], [(30, 1)]⟩,
        .completed (knownWith stalled) { earlyStuck with reportedCheckComplete := some true, reportedTimely := true }) ∧
    InsecureControlDataDesynchronization
      (controlModel (knownWith stalled) { earlyStuck with reportedCheckComplete := some true }) () ∧
    UnboundedSpeculativeWriteRequest
      (requestModel (knownWith stalled) { earlyStuck with reportedTimely := true }) () := by
  refine ⟨by decide, ?_⟩
  rw [transfer_defect_iff _ _ _ rfl, request_defect_iff _ _ _ rfl]
  decide

theorem failure_after_transfer_keeps_effects_and_audit (history) :
    execute failAfter environment (some .pending) (some none) machine request history =
      (({ successMachine with received := [earlyTransfer] },
        .completed known { earlyObservation with failures := [.downstreamFailed] }),
       history ++ [⟨40, .completed true true true .passed [.downstreamFailed]⟩]) := by rfl

theorem denied_all_is_not_legal_availability :
    (evaluate denyAll environment (some .pending) (some none) machine request).1 = machine ∧
    (evaluate denyAll environment (some .pending) (some none) machine request).1 ≠ successMachine ∧
    (evaluate denyData environment (some .pending) (some none) machine request).1.received = [] ∧
    (evaluate denyData environment (some .pending) (some none) machine request).1.received ≠ successMachine.received := by decide

theorem stalled_owner_blocks_another_manager :
    evaluate safe environment (some .pending) (some none) { machine with holder := some ⟨1, 2, 99, 4⟩ } request =
      stopped { machine with holder := some ⟨1, 2, 99, 4⟩ } known .busBusy := by decide

def late : List Operation := [.manager (.tick 6), .manager (.supply 73), .check true,
  .manager .finish, .manager .release]
def exactDeadline : List Operation := [.manager (.tick 5), .manager (.supply 73), .check true,
  .manager .finish, .manager .release]
def immediate : List Operation := [.manager (.supply 73), .check true, .manager .finish, .manager .release]

theorem deadline_is_inclusive_and_release_based :
    timely 105 (forecast (knownWith exactDeadline) 100).releasedAt = true ∧
    timely 105 (forecast (knownWith late) 100).releasedAt = false ∧
    timely 100 (forecast { known with budget := 0, continuation := immediate } 100).releasedAt = true ∧
    timely 105 (forecast (knownWith (steps ++ [.manager (.tick 1000)])) 100).releasedAt = true := by decide

theorem completion_without_release_is_not_timely :
    (forecast (knownWith [.manager (.supply 73), .manager .finish]) 100).finished = true ∧
    timely 105 (forecast (knownWith [.manager (.supply 73), .manager .finish]) 100).releasedAt = false ∧
    timely 105 (forecast (knownWith []) 100).releasedAt = false := by decide

theorem non_speculative_scopes_are_distinct :
    ({ known with kind := .read }).speculativeScope = false ∧
    ({ known with data := some 0 }).speculativeScope = false ∧
    ({ known with topology := { topology with managers := [10] } }).speculativeScope = false ∧
    ({ known with topology := { topology with sharedBus := false } }).speculativeScope = false ∧
    ({ known with topology := { topology with onChip := false } }).speculativeScope = false ∧
    ({ known with topology := { topology with hardware := false } }).speculativeScope = true := by decide

theorem non_hardware_or_no_required_check_excludes_1264 :
    ¬ InsecureControlDataDesynchronization
      (controlModel { known with topology := { topology with hardware := false } } earlyObservation) () ∧
    ¬ InsecureControlDataDesynchronization (controlModel { known with required := false } earlyObservation) () := by
  rw [transfer_defect_iff _ _ _ rfl, transfer_defect_iff _ _ _ rfl]
  decide

theorem complete_denial_is_distinct_from_incomplete_check :
    ¬ InsecureControlDataDesynchronization
      (controlModel known { earlyObservation with transfer := some { earlyTransfer with checkComplete := true } }) () := by
  rw [transfer_defect_iff _ _ _ rfl]
  decide

theorem manager_protocol_errors_are_explicit :
    (run [.manager .finish] (initial 100 none)).failure = some .completionWithoutData ∧
    (run [.manager .release] (initial 100 none)).failure = some .releaseBeforeCompletion ∧
    (run [.manager (.supply 2)] (initial 100 (some 1))).failure = some .duplicateData ∧
    (run [.manager .finish, .manager (.supply 2)] (initial 100 (some 1))).failure = some .dataAfterCompletion ∧
    (run [.manager .finish, .manager .finish] (initial 100 (some 1))).failure = some .repeatedCompletion ∧
    (run [.manager .finish, .manager .release, .manager .release] (initial 100 (some 1))).failure = some .repeatedRelease ∧
    (run [.manager .stall, .manager (.supply 2), .manager .finish, .manager .release] (initial 100 none)) =
      ⟨100, none, false, none, some .managerStalled⟩ := by decide

theorem original_effects_are_preserved :
    (evaluate safe environment (some .pending) (some none)
      { machine with requests := [receipt known 50], received := [earlyTransfer], committed := [(key, 2)], cache := [(30, 7)] }
      request).1 =
      { successMachine with
        requests := [receipt known 50, receipt known 100]
        received := [earlyTransfer, checkedTransfer]
        committed := [(key, 2), (key, 73)]
        cache := [(30, 7), (30, 1)] } := by decide

theorem unknown_topologies_retains_original_request_and_audit (history) :
    execute safe ({ environment with topologies := none }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTopologies (request)), history ++ [⟨40, .unavailable .unknownTopologies⟩]) := by rfl

theorem missing_topology_retains_original_request_and_audit (history) :
    execute safe ({ environment with topologies := some [] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .missingTopology (request)), history ++ [⟨40, .unavailable .missingTopology⟩]) := by rfl

theorem ambiguous_topology_retains_original_request_and_audit (history) :
    execute safe ({ environment with topologies := some [((1, 2, 4), some topology), ((1, 2, 4), some topology)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .ambiguousTopology (request)), history ++ [⟨40, .unavailable .ambiguousTopology⟩]) := by rfl

theorem unknown_topology_retains_original_request_and_audit (history) :
    execute safe ({ environment with topologies := some [((1, 2, 4), none)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTopology (request)), history ++ [⟨40, .unavailable .unknownTopology⟩]) := by rfl

theorem missing_manager_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with manager := 99 }) history =
      ((machine, .unavailable (.missingManager 99) ({ request with manager := 99 })), history ++ [⟨40, .unavailable (.missingManager 99)⟩]) := by rfl

theorem ambiguous_manager_retains_original_request_and_audit (history) :
    execute safe ({ environment with topologies := some [((1, 2, 4), some { topology with managers := [10, 10] })] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable (.ambiguousManager 10) (request)), history ++ [⟨40, .unavailable (.ambiguousManager 10)⟩]) := by rfl

theorem unknown_transactions_retains_original_request_and_audit (history) :
    execute safe ({ environment with transactions := none }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTransactions (request)), history ++ [⟨40, .unavailable .unknownTransactions⟩]) := by rfl

theorem missing_transaction_retains_original_request_and_audit (history) :
    execute safe ({ environment with transactions := some [] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .missingTransaction (request)), history ++ [⟨40, .unavailable .missingTransaction⟩]) := by rfl

theorem ambiguous_transaction_retains_original_request_and_audit (history) :
    execute safe ({ environment with transactions := some [(key, some contract), (key, some contract)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .ambiguousTransaction (request)), history ++ [⟨40, .unavailable .ambiguousTransaction⟩]) := by rfl

theorem unknown_transaction_retains_original_request_and_audit (history) :
    execute safe ({ environment with transactions := some [(key, none)] }) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownTransaction (request)), history ++ [⟨40, .unavailable .unknownTransaction⟩]) := by rfl

theorem manager_mismatch_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with manager := 20 }) history =
      ((machine, .unavailable .managerMismatch ({ request with manager := 20 })), history ++ [⟨40, .unavailable .managerMismatch⟩]) := by rfl

theorem unknown_check_requirement_retains_original_request_and_audit (history) :
    execute safe ((envWith { contract with required := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownCheckRequirement (request)), history ++ [⟨40, .unavailable .unknownCheckRequirement⟩]) := by rfl

theorem unknown_budget_retains_original_request_and_audit (history) :
    execute safe ((envWith { contract with budget := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownBudget (request)), history ++ [⟨40, .unavailable .unknownBudget⟩]) := by rfl

theorem unknown_continuation_retains_original_request_and_audit (history) :
    execute safe ((envWith { contract with continuation := none })) (some .pending) (some none) machine (request) history =
      ((machine, .unavailable .unknownContinuation (request)), history ++ [⟨40, .unavailable .unknownContinuation⟩]) := by rfl

theorem other_snapshot_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with snapshot := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with snapshot := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩]) := by rfl

theorem other_bus_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with bus := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with bus := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩]) := by rfl

theorem other_incarnation_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with incarnation := 99 } }) history =
      ((machine, .unavailable .missingTopology ({ request with key := { key with incarnation := 99 } })), history ++ [⟨40, .unavailable .missingTopology⟩]) := by rfl

theorem other_transaction_retains_original_request_and_audit (history) :
    execute safe (environment) (some .pending) (some none) machine ({ request with key := { key with transaction := 99 } }) history =
      ((machine, .unavailable .missingTransaction ({ request with key := { key with transaction := 99 } })), history ++ [⟨40, .unavailable .missingTransaction⟩]) := by rfl

theorem unknown_check_is_not_pending (history) :
    execute safe environment none (some none) machine request history =
      ((machine, .unavailable .unknownCheckStatus request), history ++ [⟨40, .unavailable .unknownCheckStatus⟩]) := by rfl

theorem unknown_data_is_not_awaiting_data (history) :
    execute safe environment (some .pending) none machine request history =
      ((machine, .unavailable .unknownData request), history ++ [⟨40, .unavailable .unknownData⟩]) := by rfl

theorem incomplete_protocol_retains_bus_and_diagnostic :
    evaluate unbounded (envWith { contract with continuation := some [] })
      (some .pending) (some none) machine request =
      (⟨100, some key, [receipt (knownWith []) 100], [], [], []⟩,
        .completed (knownWith []) ⟨some (receipt (knownWith []) 100), none, initial 100 none,
          .pending, none, false, [.incompleteProtocol]⟩) := by decide

theorem duplicate_check_does_not_erase_denial :
    evaluate early (envWith { contract with continuation := some (deniedSteps ++ [.check true]) })
      (some .pending) (some none) machine request =
      (⟨101, none, [receipt (knownWith (deniedSteps ++ [.check true])) 100], [earlyTransfer], [], [(30, 1)]⟩,
        .completed (knownWith (deniedSteps ++ [.check true]))
          { deniedObservation with
            request := some (receipt (knownWith (deniedSteps ++ [.check true])) 100)
            failures := [.securityRejected, .duplicateCheck] }) := by decide

end CWE.BusTransactionsExamples
