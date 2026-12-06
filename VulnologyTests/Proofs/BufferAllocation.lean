import Vulnology.Mod.BufferAllocation

namespace VulnologyTests.Proofs.BufferAllocation

theorem allocation_undersized : (
open CWE CWE.AllocationExamples in IncorrectBufferSize (sizing (-1)) 8
) :=
CWE.AllocationExamples.undersized_calculation

theorem allocation_padding : (
open CWE CWE.AllocationExamples in ∀ input, ¬ IncorrectBufferSize (sizing 4) input
) :=
CWE.AllocationExamples.padding_is_not_a_size_error

theorem allocation_overflow_chain : (
open CWE CWE.AllocationExamples in IntegerOverflowToBufferOverflow wrappingAllocation 300
) :=
CWE.AllocationExamples.overflow_allocation_chain

theorem allocation_chain_integer : (
open CWE CWE.AllocationExamples in IntegerOverflow wrappingAllocation.integer 300
) :=
CWE.AllocationExamples.chain_lifts_to_integer

theorem allocation_chain_sizing : (
open CWE CWE.AllocationExamples in IncorrectBufferSize wrappingAllocation.sizing 300
) :=
CWE.AllocationExamples.chain_lifts_to_size

theorem allocation_chain_write : (
open CWE CWE.AllocationExamples in OutOfBoundsWrite wrappingAllocation.access 300
) :=
CWE.AllocationExamples.chain_lifts_to_write

theorem allocation_chain_used_calculation : (
open CWE CWE.AllocationExamples in IncorrectCalculation wrappingAllocation.integer.calculation 300
) :=
CWE.AllocationExamples.chain_lifts_to_calculation

theorem allocation_independent_errors : (
open CWE CWE.AllocationExamples in IntegerOverflow unrelatedWrite.integer 300 ∧ OutOfBoundsWrite unrelatedWrite.access 300 ∧ ¬ IntegerOverflowToBufferOverflow unrelatedWrite 300
) :=
CWE.AllocationExamples.independent_errors_do_not_form_chain

theorem allocation_independent_sizing : (
open CWE CWE.AllocationExamples in IntegerOverflow independentShortAllocation.integer 300 ∧ OutOfBoundsWrite independentShortAllocation.access 300 ∧ ¬ IntegerOverflowToBufferOverflow independentShortAllocation 300
) :=
CWE.AllocationExamples.constant_bad_allocator_is_not_overflow_causality

theorem allocation_sufficient_all_inputs : (
open CWE CWE.AllocationExamples in ∀ input, ¬ IntegerOverflowToBufferOverflow fallbackAllocation input
) :=
CWE.AllocationExamples.fallback_prevents_chain

theorem allocation_overflow_insufficient : (
open CWE CWE.AllocationExamples in IntegerOverflow fallbackAllocation.integer 300 ∧ ¬ IntegerOverflowToBufferOverflow fallbackAllocation 300
) :=
CWE.AllocationExamples.overflow_alone_is_insufficient

theorem allocation_independent_overrun : (
open CWE CWE.AllocationExamples in OutOfBoundsWrite extraOverrun.access 300 ∧ ¬ IntegerOverflowToBufferOverflow extraOverrun 300
) :=
CWE.AllocationExamples.extra_overrun_is_not_this_chain

theorem allocation_changes_extent : (
open CWE in ∀ {Request Buffer : Type} (m : OverflowAllocation Request Buffer) request, IntegerOverflowToBufferOverflow m request → ∃ amount size, m.allocates request amount size ∧ m.extentFromResult request amount < m.extentFromResult request (m.integer.exact request)
) :=
by intro Request Buffer m request h; exact CWE.overflowAllocationChain_changes_allocation_extent h

theorem allocation_wrong_sizing_target : (
open CWE CWE.AllocationExamples in ¬ IncorrectBufferSize wrongTargetSizing 8
) :=
CWE.AllocationExamples.another_allocation_is_not_this_target

theorem case_680_to_190_refinement : (
open CWE in ∀ {Request : Type} {Buffer : Type}
  {m : OverflowAllocation Request Buffer} {request : Request},
  IntegerOverflowToBufferOverflow m request → IntegerOverflow m.integer request
) :=
@CWE.overflowAllocationChain_implies_integerOverflow

end VulnologyTests.Proofs.BufferAllocation
