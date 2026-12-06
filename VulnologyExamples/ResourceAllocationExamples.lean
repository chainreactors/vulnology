import Vulnology.Mod.ResourceAllocationProperties

namespace CWE.ResourceAllocationExamples

open ResourceAllocationRuntime

abbrev afterAllocation (program : Program) (size : Nat) : ResourceAllocationRuntime.State :=
  (dispatch program referenceApprovals (some 6) initial (.allocate 1 0 size)).1

abbrev allocationFor (program : Program) (size : Nat) : Allocation :=
  ⟨1,0,size,1,0,.bounded 2 2,program.size,program.count⟩

theorem one_no_effective (program : Program) (size : Nat) (allocation : Allocation)
    (actual : (afterAllocation program size).events = [.allocated allocation])
    (actor : allocation.actor = 1)
    (missing : ¬ EffectiveAppliedRestriction (model program referenceApprovals 6)
      initial (.allocate 1 0 size) (afterAllocation program size) () 1 () .size 2) :
    AllocationWithoutIntendedLimits (model program referenceApprovals 6) := by
  refine ⟨[],initial,.allocate 1 0 size,afterAllocation program size,(),1,(),.size,2,
    .nil _,⟨rfl,rfl⟩,?_,?_,trivial,trivial,trivial,?_,missing⟩
  · exact ⟨allocation,actual⟩
  · exact ⟨allocation,actual,actor⟩
  · exact ⟨2,2,rfl,rfl⟩

theorem small_missing_770 : AllocationWithoutIntendedLimits (model absentProgram referenceApprovals 6) := by
  apply one_no_effective absentProgram 1 (allocationFor absentProgram 1) rfl rfl
  rintro ⟨⟨allocation,last,applied⟩,_⟩
  change some (allocationFor absentProgram 1) = some allocation at last
  cases last
  change false = true at applied
  cases applied

theorem small_skipped_770 : AllocationWithoutIntendedLimits (model skippedProgram referenceApprovals 6) := by
  apply one_no_effective skippedProgram 1 (allocationFor skippedProgram 1) rfl rfl
  rintro ⟨⟨allocation,last,applied⟩,_⟩
  change some (allocationFor skippedProgram 1) = some allocation at last
  cases last
  change false = true at applied
  cases applied

theorem reversed_applied_but_incorrect :
    IncorrectAppliedLimit (model reversedProgram referenceApprovals 6)
      initial (.allocate 1 0 2) (afterAllocation reversedProgram 2) () 1 () .size 2 := by
  refine ⟨⟨allocationFor reversedProgram 2,rfl,rfl⟩,?_⟩
  intro sound
  have invalid := sound 3 (by change 3 ∈ supportedAmounts .size 6; decide) ⟨allocationFor reversedProgram 2,rfl,rfl⟩
  exact (by decide : ¬ (3 ≤ 2)) invalid

theorem reversed_770 : AllocationWithoutIntendedLimits (model reversedProgram referenceApprovals 6) :=
  one_no_effective reversedProgram 2 (allocationFor reversedProgram 2) rfl rfl
    (incorrectLimit_not_effective reversed_applied_but_incorrect)

theorem missing_small_is_not_excess :
    (evaluate absentProgram (referenceRequest [.allocate 1 0 1])).error = none ∧
    used (evaluate absentProgram (referenceRequest [.allocate 1 0 1])).state = 1 ∧
    1 ≤ 2 := by decide

theorem missing_400 : ImproperLimitedResourceControl (control absentProgram referenceApprovals 6) := by
  refine ⟨[],initial,.allocate 1 0 1,afterAllocation absentProgram 1,(),.nil _,⟨rfl,rfl⟩,
    Or.inl ⟨allocationFor absentProgram 1,rfl⟩,trivial,trivial,?_⟩
  intro controlled
  have impossible := controlled.2
  change false = true at impossible
  cases impossible

abbrev beforeMaintenance : ResourceAllocationRuntime.State := afterAllocation lostTrackingProgram 1
abbrev afterMaintenance : ResourceAllocationRuntime.State :=
  (dispatch lostTrackingProgram referenceApprovals (some 6) beforeMaintenance .maintain).1

theorem maintenance_only_400 : ImproperLimitedResourceControl (control lostTrackingProgram referenceApprovals 6) := by
  refine ⟨[.allocate 1 0 1],beforeMaintenance,.maintain,afterMaintenance,(),
    .cons ⟨rfl,rfl⟩ (.nil _),⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,trivial,trivial,?_⟩
  intro controlled
  have impossible := controlled.1
  change false = true at impossible
  cases impossible

theorem maintenance_does_not_allocate_or_exceed :
    ¬ allocated beforeMaintenance afterMaintenance ∧
    used beforeMaintenance = 1 ∧ used afterMaintenance = 1 ∧
    allocationsControlled 6 afterMaintenance = true := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rintro ⟨allocation,actual⟩
  change [Event.allocated (allocationFor lostTrackingProgram 1),.maintained] =
    [Event.allocated (allocationFor lostTrackingProgram 1),.allocated allocation] at actual
  cases actual

def peak : PeakScenario := ⟨true,true,true,6⟩
def sequential : PeakScenario := ⟨true,true,true,3⟩
def exclusive : PeakScenario := ⟨true,true,false,6⟩
def unapproved : PeakScenario := ⟨false,true,true,6⟩
def illegitimate : PeakScenario := ⟨true,false,true,6⟩

theorem approved_peak_410 : InsufficientResourcePool (peakModel 4 peak) :=
  ⟨(),(),trivial,rfl,rfl,rfl,by decide⟩

theorem sequential_reuse_is_not_peak_410 : ¬ InsufficientResourcePool (peakModel 4 sequential) := by
  apply adequateCapacity_excludes_410
  intro pool scenario _ _ _ _
  change 3 ≤ 4
  decide

theorem exclusive_is_not_peak_410 : ¬ InsufficientResourcePool (peakModel 4 exclusive) := by
  rintro ⟨pool,scenario,_,_,_,impossible,_⟩
  cases impossible

theorem unapproved_is_not_peak_410 : ¬ InsufficientResourcePool (peakModel 4 unapproved) := by
  rintro ⟨pool,scenario,_,impossible,_,_,_⟩
  cases impossible

theorem illegitimate_is_not_peak_410 : ¬ InsufficientResourcePool (peakModel 4 illegitimate) := by
  rintro ⟨pool,scenario,_,_,impossible,_,_⟩
  cases impossible

theorem denied_is_not_insufficient_capacity :
    (evaluate denyProgram (referenceRequest [.allocate 1 0 1])).error = some .denied ∧
    ¬ InsufficientResourcePool (peakModel 6 peak) := by
  refine ⟨rfl,?_⟩
  apply adequateCapacity_excludes_410
  intro pool scenario _ _ _ _
  change 6 ≤ 6
  decide

/-- Every supported request admitted by this target's independent two-cell
single-allocation approval really allocates, rather than returning a label. -/
theorem all_legal_sizes_really_allocate (size : Nat) (legal : size ∈ [1,2]) :
    (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).error = none ∧
    (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).state.events =
      [.allocated (allocationFor checkedProgram size)] ∧
    used (evaluate checkedProgram (referenceRequest [.allocate 1 0 size])).state = size := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem release_and_address_reuse_are_real :
    let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 2,.release (pointer 0 1 2),.allocate 1 0 2])
    actual.error = none ∧ used actual.state = 2 ∧
    actual.state.heap.nextLifetime = 3 ∧
    actual.state.events = [.allocated (allocationFor checkedProgram 2),.released 1,
      .allocated ⟨1,0,2,2,0,.bounded 2 2,.checked 2,.checked 2⟩] ∧
    actual.state.heap.resources.length = 2 ∧
    actual.state.heap.audit.length = 3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem count_limit_retains_two_actual_allocations :
    let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 1,.allocate 1 1 1,.allocate 1 2 1,.maintain])
    actual.error = some (.countLimit 3) ∧ used actual.state = 2 ∧
    actual.state.events.length = 2 ∧ actual.state.errors = [.countLimit 3] ∧
    actual.state.heap.audit.length = 2 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem address_failure_retains_heap_audit_and_stops :
    let actual := evaluate checkedProgram (referenceRequest
      [.allocate 1 0 1,.allocate 1 0 1,.allocate 1 1 1])
    actual.error = some (.heap .addressInUse) ∧ used actual.state = 1 ∧
    actual.state.events.length = 1 ∧ actual.state.errors = [.heap .addressInUse] ∧
    actual.state.heap.audit.length = 2 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem pool_capacity_error_keeps_partial_heap :
    let actual := evaluate absentProgram ⟨811,some [.allocate 1 0 3,.allocate 1 3 3],
      referenceApprovals,some 4⟩
    actual.error = some (.poolCapacity 3 1) ∧ used actual.state = 3 ∧
    actual.state.events.length = 1 := ⟨rfl,rfl,rfl⟩

theorem unknown_configuration_retained :
    let request : Request := ⟨811,some [.allocate 1 0 1],none,some 6⟩
    let actual := evaluate checkedProgram request
    actual.error = some .missingApprovals ∧ actual.state.errors = [.missingApprovals] ∧
    (execute (evaluate checkedProgram) request []).2 = [⟨811,actual⟩] := ⟨rfl,rfl,rfl⟩

theorem duplicate_actor_is_ambiguous :
    (evaluate checkedProgram ⟨811,some [.allocate 1 0 1],
      some [(1,.bounded 2 2),(1,.bounded 2 2)],some 6⟩).error = some .ambiguousActor := rfl

theorem no_default_capacity :
    (evaluate checkedProgram ⟨811,some [.allocate 1 0 1],referenceApprovals,none⟩).error =
      some .missingCapacity := rfl

theorem no_default_size_layout :
    (evaluate checkedProgram (referenceRequest [.allocate 1 0 4])).error =
      some (.heap .unknownLayout) := rfl

theorem peak_without_execution_and_unknown_errors :
    assessCapacity ⟨812,some 4,some peak⟩ = .ok true ∧
    assessCapacity ⟨812,none,some peak⟩ = .error .missingCapacity ∧
    assessCapacity ⟨812,some 4,none⟩ = .error .missingPeak ∧
    assessCapacity ⟨812,some 4,some exclusive⟩ = .error .invalidPeak := ⟨rfl,rfl,rfl,rfl⟩

def countFourProgram : Program := ⟨.checked 2,.checked 4,true,false⟩
def countThreeApprovals : Option (List (Nat × Approval)) := some [(1,.bounded 2 3)]
def fourAllocations : List Command :=
  [.allocate 1 0 1,.allocate 1 1 1,.allocate 1 2 1,.allocate 1 3 1]

theorem count_four_is_supported_and_incorrect :
    4 ∈ supportedAmounts .count 6 ∧
    (Restriction.checked 4).sound (supportedAmounts .count 6) 3 = false ∧
    let actual := evaluate countFourProgram ⟨811,some fourAllocations,countThreeApprovals,some 6⟩
    actual.error = none ∧ activeCount actual.state 1 = 4 ∧ used actual.state = 4 ∧
    allocationsControlled 6 actual.state = false := ⟨by decide,rfl,rfl,rfl,rfl,rfl⟩

def concurrentWorkload : WorkloadRequest := referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]]
def sequentialWorkload : WorkloadRequest := referenceWorkload 3 [[⟨1,3⟩],[⟨2,3⟩]]
def concurrentObservation : WorkloadObservation := ⟨3,[6],6,true⟩

theorem actual_concurrent_peak_410_without_allocations :
    observeWorkload concurrentWorkload = .ok concurrentObservation ∧
    concurrentWorkload.allocation.commands = some [] ∧
    InsufficientResourcePool (workloadModel concurrentWorkload concurrentObservation) :=
  ⟨rfl,rfl,interpreted_workload_410 _ _ rfl (by decide)⟩

theorem actual_sequential_reuse_takes_max :
    observeWorkload sequentialWorkload = .ok ⟨3,[3,3],3,false⟩ := rfl

theorem actual_exclusive_and_illegal_peaks_rejected :
    observeWorkload (referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]] [(1,2)]) =
      .error (.incompatibleConcurrentDemand 1) ∧
    observeWorkload (referenceWorkload 3 [[⟨1,4⟩]]) = .error (.illegitimateDemand 1 4) ∧
    observeWorkload (referenceWorkload 3 [[⟨1,1⟩,⟨1,1⟩]]) = .error (.duplicateDemandActor 1) ∧
    observeWorkload (referenceWorkload 3 [[⟨3,1⟩]]) = .error .unknownDemandActor :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem unknown_workload_metadata_is_not_an_empty_table :
    observeWorkload {concurrentWorkload with demandApprovals := none} = .error .missingDemandApprovals ∧
    observeWorkload {concurrentWorkload with exclusions := none} = .error .missingExclusions ∧
    observeWorkload {concurrentWorkload with phases := none} = .error .missingPhases ∧
    observeWorkload {concurrentWorkload with allocation :=
      {concurrentWorkload.allocation with capacity := none}} = .error .missingCapacity :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem actual_workload_failures_retain_history (history : List WorkloadAudit) :
    (executeWorkload observeWorkload
      (referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]] [(1,2)]) history).2 =
      history ++ [⟨811,.error (.incompatibleConcurrentDemand 1)⟩] := rfl

theorem count_mechanism_770 :
    AllocationWithoutIntendedLimits (model countFourProgram countThreeApprovals 6) := by
  let after := (dispatch countFourProgram countThreeApprovals (some 6) initial (.allocate 1 0 1)).1
  let record : Allocation := ⟨1,0,1,1,0,.bounded 2 3,.checked 2,.checked 4⟩
  refine ⟨[],initial,.allocate 1 0 1,after,(),1,(),.count,3,.nil _,⟨rfl,rfl⟩,
    ⟨record,rfl⟩,⟨record,rfl,rfl⟩,trivial,trivial,trivial,⟨2,3,rfl,rfl⟩,?_⟩
  intro effective
  have invalid := effective.2 4
    (by change 4 ∈ supportedAmounts .count 6; decide) ⟨record,rfl,rfl⟩
  exact (by decide : ¬ (4 ≤ 3)) invalid

end CWE.ResourceAllocationExamples
