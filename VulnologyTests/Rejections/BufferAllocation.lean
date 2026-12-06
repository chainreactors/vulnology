import VulnologyTests.Assert
import Vulnology.Mod.BufferAllocation

namespace VulnologyTests.Rejections.BufferAllocation

-- allocation-padding-error-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IncorrectBufferSize (sizing 4) 8
) :=
CWE.AllocationExamples.undersized_calculation

-- allocation-unrelated-chain-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IntegerOverflowToBufferOverflow unrelatedWrite 300
) :=
CWE.AllocationExamples.overflow_allocation_chain

-- allocation-independent-cause-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IntegerOverflowToBufferOverflow independentShortAllocation 300
) :=
CWE.AllocationExamples.overflow_allocation_chain

-- allocation-fallback-chain-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IntegerOverflowToBufferOverflow fallbackAllocation 300
) :=
CWE.AllocationExamples.overflow_allocation_chain

-- allocation-extra-overrun-chain-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IntegerOverflowToBufferOverflow extraOverrun 300
) :=
CWE.AllocationExamples.overflow_allocation_chain

-- allocation-wrong-target-overclaim
expect_proof_error
example : (
open CWE CWE.AllocationExamples in IncorrectBufferSize wrongTargetSizing 8
) :=
CWE.AllocationExamples.undersized_calculation

end VulnologyTests.Rejections.BufferAllocation
