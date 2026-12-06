import VulnologyTests.Assert
import VulnologyExamples.ResourceAllocationExamples

namespace VulnologyTests.Rejections.ResourceAllocationExamples

-- resource-allocation-overclaim-checked-small-is-770
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in AllocationWithoutIntendedLimits (model checkedProgram referenceApprovals 6)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in small_missing_770

-- resource-allocation-overclaim-unrestricted-is-required
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (model checkedProgram (some [(1,.unrestricted)]) 6).required () 1 () .size 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by exact ⟨2,2,rfl,rfl⟩

-- resource-allocation-overclaim-missing-approval-is-unrestricted
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in approval none 1 = .ok .unrestricted
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-allocation-overclaim-sequential-summed-as-peak
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in InsufficientResourcePool (peakModel 4 sequential)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in approved_peak_410

-- resource-allocation-overclaim-exclusive-summed-as-peak
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in InsufficientResourcePool (peakModel 4 exclusive)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in approved_peak_410

-- resource-allocation-overclaim-denial-proves-capacity
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in InsufficientResourcePool (peakModel 6 peak)
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in approved_peak_410

-- resource-allocation-overclaim-missing-mechanism-needs-exhaustion
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in used (evaluate absentProgram (referenceRequest [.allocate 1 0 1])).state > 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by decide

-- resource-allocation-overclaim-count-four-domain-omitted
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (Restriction.checked 4).sound (supportedAmounts .count 6) 3 = true
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-allocation-overclaim-error-erases-partial
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in used (evaluate checkedProgram (referenceRequest [.allocate 1 0 1,.allocate 1 0 1])).state = 0
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-allocation-overclaim-sequential-workload-summed
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload sequentialWorkload = .ok ⟨3,[3,3],6,true⟩
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-allocation-overclaim-exclusive-workload-approved
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in observeWorkload (referenceWorkload 3 [[⟨1,3⟩,⟨2,3⟩]] [(1,2)]) = .ok concurrentObservation
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-allocation-overclaim-error-runs-later-command
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in (evaluate checkedProgram (referenceRequest [.allocate 1 0 1,.allocate 1 0 1,.allocate 1 1 1])).state.events.length = 2
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in by rfl

-- resource-control-unlimited-resource-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in ImproperLimitedResourceControl { (control absentProgram referenceApprovals 6) with limited := fun _ => False }
) :=
open CWE CWE.ResourceAllocationRuntime CWE.ResourceAllocationExamples in missing_400

end VulnologyTests.Rejections.ResourceAllocationExamples
