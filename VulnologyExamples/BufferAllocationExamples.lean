import VulnologyExamples.CalculationExamples
import VulnologyExamples.BufferBoundsExamples
import Vulnology.CWE.CWE131BufferSize
import Vulnology.CWE.CWE680OverflowAllocationChain

namespace CWE.AllocationExamples

open CalculationExamples IntegerEvaluation

abbrev sizing (delta : Int) : BufferSizeCalculation Nat Nat where
  calculation := {
    inScope := fun _ => True
    produced := fun input result => result = (input : Int) + delta
    correct := fun input result => (input : Int) ≤ result
    consumed := fun input result _ => result = (input : Int) + delta }
  target := id
  needed := id
  forAllocation := fun input buffer amount => buffer = input ∧ amount = (input : Int) + delta
  correctSufficient := fun _ _ sufficient => sufficient

theorem undersized_calculation : IncorrectBufferSize (sizing (-1)) 8 :=
  ⟨trivial, 7, rfl, ⟨rfl, rfl⟩, by decide⟩

abbrev wrongTargetSizing : BufferSizeCalculation Nat Nat :=
  { sizing (-1) with
    forAllocation := fun input buffer amount => buffer = input + 1 ∧ amount = (input : Int) - 1 }

theorem another_allocation_is_not_this_target : ¬ IncorrectBufferSize wrongTargetSizing 8 := by
  rintro ⟨_, _, _, allocated, _⟩
  have impossible : (8 : Nat) = 9 := allocated.1
  omega

theorem padding_is_not_a_size_error (input : Nat) : ¬ IncorrectBufferSize (sizing 4) input := by
  apply correctBufferSizes_exclude_incorrectBufferSize
  intro request amount _ produced _
  change amount = (request : Int) + 4 at produced
  change (request : Int) ≤ amount
  omega

abbrev wrappingAllocation : OverflowAllocation Nat Nat where
  integer := (exactWrap unsignedByte).reindex Int.ofNat
  access := {
    inScope := fun _ => True
    extent := fun buffer => (unsignedByte.wrap (buffer : Int)).toNat
    reads := fun _ _ _ => False
    writes := fun request buffer offset => buffer = request ∧ 0 ≤ offset ∧ offset < (request : Int) }
  target := id
  needed := id
  extentFromResult := fun _ amount => amount.toNat
  allocates := fun request amount size => amount = unsignedByte.wrap (request : Int) ∧ size = amount.toNat
  allocationFollowsResult := fun _ _ _ allocated => allocated.2
  allocationConsumes := fun _ _ _ allocated => ⟨rfl, congrArg some allocated.1⟩

theorem overflow_allocation_chain : IntegerOverflowToBufferOverflow wrappingAllocation 300 :=
  ⟨trivial, trivial, by decide, by decide, 44, 44, 44, rfl, by decide, ⟨rfl, rfl⟩,
    rfl, by decide, ⟨rfl, by decide, by decide⟩, by decide, by decide⟩

theorem chain_lifts_to_integer : IntegerOverflow wrappingAllocation.integer 300 :=
  overflowAllocationChain_implies_integerOverflow overflow_allocation_chain

theorem chain_lifts_to_size : IncorrectBufferSize wrappingAllocation.sizing 300 :=
  overflowAllocationChain_implies_incorrectBufferSize overflow_allocation_chain

theorem chain_lifts_to_write : OutOfBoundsWrite wrappingAllocation.access 300 :=
  overflowAllocationChain_implies_outOfBoundsWrite overflow_allocation_chain

theorem chain_lifts_to_calculation : IncorrectCalculation wrappingAllocation.integer.calculation 300 :=
  overflowAllocationChain_implies_incorrectCalculation overflow_allocation_chain

abbrev unrelatedWrite : OverflowAllocation Nat Nat :=
  { wrappingAllocation with access := { wrappingAllocation.access with
      writes := fun request buffer offset => buffer = request + 1 ∧ offset = (request : Int) } }

theorem independent_errors_do_not_form_chain :
    IntegerOverflow unrelatedWrite.integer 300 ∧ OutOfBoundsWrite unrelatedWrite.access 300 ∧
      ¬ IntegerOverflowToBufferOverflow unrelatedWrite 300 := by
  refine ⟨chain_lifts_to_integer, ⟨trivial, 301, 300, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · change ¬ (0 ≤ (300 : Int) ∧ 300 < 45)
    decide
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, write, _⟩
  have impossible : (300 : Nat) = 301 := write.1
  omega

abbrev independentShortAllocation : OverflowAllocation Nat Nat :=
  { wrappingAllocation with
    access := { wrappingAllocation.access with extent := fun _ => 0 }
    extentFromResult := fun _ _ => 0
    allocates := fun request amount size => amount = unsignedByte.wrap (request : Int) ∧ size = 0
    allocationFollowsResult := fun _ _ _ allocated => allocated.2
    allocationConsumes := fun _ _ _ allocated => ⟨rfl, congrArg some allocated.1⟩ }

theorem constant_bad_allocator_is_not_overflow_causality :
    IntegerOverflow independentShortAllocation.integer 300 ∧
      OutOfBoundsWrite independentShortAllocation.access 300 ∧
        ¬ IntegerOverflowToBufferOverflow independentShortAllocation 300 := by
  refine ⟨chain_lifts_to_integer, ⟨trivial, 300, 0, ⟨rfl, by decide, by decide⟩, ?_⟩, ?_⟩
  · change ¬ (0 ≤ (0 : Int) ∧ 0 < 0)
    decide
  rintro ⟨_, _, corrected, _⟩
  exact (by decide : ¬ (300 ≤ 0)) corrected

abbrev fallbackAllocation : OverflowAllocation Nat Nat :=
  { wrappingAllocation with
    access := { wrappingAllocation.access with extent := id }
    extentFromResult := fun request _ => request
    allocates := fun request amount size => amount = unsignedByte.wrap (request : Int) ∧ size = request
    allocationFollowsResult := fun _ _ _ allocated => allocated.2
    allocationConsumes := fun _ _ _ allocated => ⟨rfl, congrArg some allocated.1⟩ }

theorem fallback_prevents_chain (input : Nat) :
    ¬ IntegerOverflowToBufferOverflow fallbackAllocation input := by
  apply sufficientAllocations_exclude_overflowAllocationChain
  intro request amount size allocated
  exact Nat.le_of_eq allocated.2.symm

theorem overflow_alone_is_insufficient : IntegerOverflow fallbackAllocation.integer 300 ∧
    ¬ IntegerOverflowToBufferOverflow fallbackAllocation 300 :=
  ⟨chain_lifts_to_integer, fallback_prevents_chain 300⟩

abbrev extraOverrun : OverflowAllocation Nat Nat :=
  { wrappingAllocation with access := { wrappingAllocation.access with
      writes := fun request buffer offset => buffer = request ∧ offset = (request : Int) + 10 } }

theorem extra_overrun_is_not_this_chain :
    OutOfBoundsWrite extraOverrun.access 300 ∧
      ¬ IntegerOverflowToBufferOverflow extraOverrun 300 := by
  refine ⟨⟨trivial, 300, 310, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · change ¬ (0 ≤ (310 : Int) ∧ 310 < 44)
    decide
  rintro ⟨_, _, _, _, _, _, offset, _, _, _, _, _, write, _, within⟩
  have position : offset = 300 + 10 := write.2
  change offset < (300 : Int) at within
  omega

end CWE.AllocationExamples
