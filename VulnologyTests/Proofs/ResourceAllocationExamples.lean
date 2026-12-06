import VulnologyExamples.ResourceAllocationExamples

namespace VulnologyTests.Proofs.ResourceAllocationExamples

theorem resource_allocation_small_missing_770 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in AllocationWithoutIntendedLimits (model absentProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in small_missing_770

theorem resource_allocation_small_skipped_770 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in AllocationWithoutIntendedLimits (model skippedProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in small_skipped_770

theorem resource_allocation_applied_incorrect_770 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in AllocationWithoutIntendedLimits (model reversedProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in reversed_770

theorem resource_allocation_applied_incorrect_is_distinct : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in IncorrectAppliedLimit (model reversedProgram referenceApprovals 6) initial (.allocate 1 0 2) (afterAllocation reversedProgram 2) () 1 () .size 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in reversed_applied_but_incorrect

theorem resource_allocation_small_is_not_exhaustion : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate absentProgram (referenceRequest [.allocate 1 0 1])).error = none ∧ used (evaluate absentProgram (referenceRequest [.allocate 1 0 1])).state = 1 ∧ 1 ≤ 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in missing_small_is_not_excess

theorem resource_allocation_missing_control_400 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ImproperLimitedResourceControl (control absentProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in missing_400

theorem resource_allocation_maintenance_only_400 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ImproperLimitedResourceControl (control lostTrackingProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in maintenance_only_400

theorem resource_allocation_maintenance_does_not_allocate : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ allocated beforeMaintenance afterMaintenance ∧ used beforeMaintenance = 1 ∧ used afterMaintenance = 1 ∧ allocationsControlled 6 afterMaintenance = true
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in maintenance_does_not_allocate_or_exceed

theorem resource_allocation_checked_model_has_no_770 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ AllocationWithoutIntendedLimits (model checkedProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in checked_model_excludes_770

theorem resource_allocation_unrestricted_independent : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ program capacity actor dimension bound, ¬ (model program (some [(actor,.unrestricted)]) capacity).required () actor () dimension bound
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in unrestricted_requires_no_bound

theorem resource_allocation_unknown_is_error : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ actor, approval none actor = .error .missingApprovals
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in unknown_approval_is_not_unrestricted

theorem resource_allocation_count_domain_exact : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ capacity amount, amount ∈ supportedAmounts .count capacity ↔ 0 < amount ∧ amount ≤ capacity
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in count_domain_exact

theorem resource_allocation_checked_sound_any_domain : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ amounts bound, (Restriction.checked bound).applied = true ∧ (Restriction.checked bound).sound amounts bound = true
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in checked_is_effective_on_supported_domain

theorem resource_allocation_770_aligned_to_400 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ program approvals capacity, AllocationWithoutIntendedLimits (model program approvals capacity) → ImproperLimitedResourceControl (control program approvals capacity)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by intro program approvals capacity weakness; exact runtime_770_implies_400 program approvals capacity weakness

theorem resource_allocation_peak_alone_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in InsufficientResourcePool (peakModel 4 peak)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in approved_peak_410

theorem resource_allocation_sequential_no_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ InsufficientResourcePool (peakModel 4 sequential)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in sequential_reuse_is_not_peak_410

theorem resource_allocation_exclusive_no_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ InsufficientResourcePool (peakModel 4 exclusive)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in exclusive_is_not_peak_410

theorem resource_allocation_unapproved_no_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ InsufficientResourcePool (peakModel 4 unapproved)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in unapproved_is_not_peak_410

theorem resource_allocation_illegitimate_no_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ¬ InsufficientResourcePool (peakModel 4 illegitimate)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in illegitimate_is_not_peak_410

theorem resource_allocation_denied_no_410 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate denyProgram (referenceRequest [.allocate 1 0 1])).error = some .denied ∧ ¬ InsufficientResourcePool (peakModel 6 peak)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in denied_is_not_insufficient_capacity

theorem resource_allocation_all_legal_sizes_available : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ size, size ∈ [1,2] → (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).error = none ∧ (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).state.events = [.allocated (allocationFor checkedProgram size)] ∧ used (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).state = size
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in all_legal_sizes_really_allocate

theorem resource_allocation_release_and_address_reuse_are_real : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 2,.release (pointer 0 1 2),.allocate 1 0 2])
    actual.error = none ∧ used actual.state = 2 ∧
    actual.state.heap.nextLifetime = 3 ∧
    actual.state.events = [.allocated (allocationFor checkedProgram 2),.released 1,
      .allocated ⟨1,0,2,2,0,.bounded 2 2,.checked 2,.checked 2⟩] ∧
    actual.state.heap.resources.length = 2 ∧
    actual.state.heap.audit.length = 3
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in release_and_address_reuse_are_real

theorem resource_allocation_count_limit_retains_two_actual_allocations : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 1,.allocate 1 1 1,.allocate 1 2 1,.maintain])
    actual.error = some (.countLimit 3) ∧ used actual.state = 2 ∧
    actual.state.events.length = 2 ∧ actual.state.errors = [.countLimit 3] ∧
    actual.state.heap.audit.length = 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in count_limit_retains_two_actual_allocations

theorem resource_allocation_address_failure_retains_heap_audit_and_stops : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 1,.allocate 1 0 1,.allocate 1 1 1])
    actual.error = some (.heap .addressInUse) ∧ used actual.state = 1 ∧
    actual.state.events.length = 1 ∧ actual.state.errors = [.heap .addressInUse] ∧
    actual.state.heap.audit.length = 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in address_failure_retains_heap_audit_and_stops

theorem resource_allocation_pool_capacity_error_keeps_partial_heap : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in let actual := evaluate absentProgram ⟨811,some [.allocate 1 0 3,.allocate 1 3 3],
      referenceApprovals,some 4⟩
    actual.error = some (.poolCapacity 3 1) ∧ used actual.state = 3 ∧
    actual.state.events.length = 1
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in pool_capacity_error_keeps_partial_heap

theorem resource_allocation_unknown_configuration_retained : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in let request : Request := ⟨811,some [.allocate 1 0 1],none,some 6⟩
    let actual := evaluate checkedProgram request
    actual.error = some .missingApprovals ∧ actual.state.errors = [.missingApprovals] ∧
    (execute (evaluate checkedProgram) request []).2 = [⟨811,actual⟩]
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in unknown_configuration_retained

theorem resource_allocation_duplicate_actor_is_ambiguous : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate checkedProgram ⟨811,some [.allocate 1 0 1],
      some [(1,.bounded 2 2),(1,.bounded 2 2)],some 6⟩).error = some .ambiguousActor
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in duplicate_actor_is_ambiguous

theorem resource_allocation_no_default_capacity : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate checkedProgram ⟨811,some [.allocate 1 0 1],referenceApprovals,none⟩).error =
      some .missingCapacity
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in no_default_capacity

theorem resource_allocation_no_default_size_layout : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate checkedProgram (referenceRequest [.allocate 1 0 4])).error =
      some (.heap .unknownLayout)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in no_default_size_layout

theorem resource_allocation_peak_without_execution_and_unknown_errors : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in assessCapacity ⟨812,some 4,some peak⟩ = .ok true ∧
    assessCapacity ⟨812,none,some peak⟩ = .error .missingCapacity ∧
    assessCapacity ⟨812,some 4,none⟩ = .error .missingPeak ∧
    assessCapacity ⟨812,some 4,some exclusive⟩ = .error .invalidPeak
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in peak_without_execution_and_unknown_errors

theorem resource_allocation_count_four_is_supported_and_incorrect : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in 4 ∈ supportedAmounts .count 6 ∧
    (Restriction.checked 4).sound (supportedAmounts .count 6) 3 = false ∧
    let actual := evaluate countFourProgram ⟨811,some fourAllocations,countThreeApprovals,some 6⟩
    actual.error = none ∧ activeCount actual.state 1 = 4 ∧ used actual.state = 4 ∧
    allocationsControlled 6 actual.state = false
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in count_four_is_supported_and_incorrect

theorem resource_allocation_actual_concurrent_peak_410_without_allocations : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload concurrentWorkload = .ok concurrentObservation ∧
    concurrentWorkload.allocation.commands = some [] ∧
    InsufficientResourcePool (workloadModel concurrentWorkload concurrentObservation)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in actual_concurrent_peak_410_without_allocations

theorem resource_allocation_actual_sequential_reuse_takes_max : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload sequentialWorkload = .ok ⟨3,[3,3],3,false⟩
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in actual_sequential_reuse_takes_max

theorem resource_allocation_actual_exclusive_and_illegal_peaks_rejected : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload (referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]] [(1,2)]) =
      .error (.incompatibleConcurrentDemand 1) ∧
    observeWorkload (referenceWorkload 3 [[⟨1,4⟩]]) = .error (.illegitimateDemand 1 4) ∧
    observeWorkload (referenceWorkload 3 [[⟨1,1⟩,⟨1,1⟩]]) = .error (.duplicateDemandActor 1) ∧
    observeWorkload (referenceWorkload 3 [[⟨3,1⟩]]) = .error .unknownDemandActor
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in actual_exclusive_and_illegal_peaks_rejected

theorem resource_allocation_unknown_workload_metadata_is_not_an_empty_table : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload {concurrentWorkload with demandApprovals := none} = .error .missingDemandApprovals ∧
    observeWorkload {concurrentWorkload with exclusions := none} = .error .missingExclusions ∧
    observeWorkload {concurrentWorkload with phases := none} = .error .missingPhases ∧
    observeWorkload {concurrentWorkload with allocation :=
      {concurrentWorkload.allocation with capacity := none}} = .error .missingCapacity
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in unknown_workload_metadata_is_not_an_empty_table

theorem resource_allocation_count_mechanism_770 : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in AllocationWithoutIntendedLimits (model countFourProgram countThreeApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in count_mechanism_770

theorem resource_allocation_run_soundness : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ program approvals capacity commands state, state.errors = [] → ∃ events, TransitionSystem.Runs (control program approvals capacity).protocol.step state events (drive program approvals (some capacity) state commands).1
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in drive_has_real_first_failure_run

theorem resource_allocation_no_action_after_error : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ program approvals capacity before command after, before.errors ≠ [] → ¬ (control program approvals capacity).protocol.step before command after
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in no_protocol_action_after_first_error

theorem resource_allocation_all_error_history : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ program approvals capacity before command, (dispatch program approvals capacity before command).1.errors = before.errors ++ (dispatch program approvals capacity before command).2.toList
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in dispatch_retains_every_error

theorem resource_allocation_all_evaluation_history : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ operation request history, execute operation request history = (operation request,history ++ [⟨request.occurrence,operation request⟩])
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in complete_history

theorem resource_allocation_all_peak_history : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ operation request history, executeCapacity operation request history = (operation request,history ++ [⟨request.occurrence,operation request⟩])
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in complete_peak_history

theorem resource_allocation_all_workload_history : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ operation request history, executeWorkload operation request history = (operation request,history ++ [⟨request.allocation.occurrence,operation request⟩])
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in workload_complete_history

theorem resource_allocation_workload_failure_history : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ∀ history, (executeWorkload observeWorkload (referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]] [(1,2)]) history).2 = history ++ [⟨811,.error (.incompatibleConcurrentDemand 1)⟩]
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in actual_workload_failures_retain_history

end VulnologyTests.Proofs.ResourceAllocationExamples
