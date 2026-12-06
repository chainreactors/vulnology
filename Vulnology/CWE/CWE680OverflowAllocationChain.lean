import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow
import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE193OffByOne
import Vulnology.CWE.BufferAccessRules
import Vulnology.CWE.CWE131BufferSize
import Vulnology.CWE.BufferAllocation

/-! CWE-680, Compound/Chain. One overflow result flows to the actual size of
the same buffer that is written beyond the allocation but within the correctly
required capacity. Independent overflow and bounds errors cannot be conjoined. -/
namespace CWE

abbrev IntegerOverflowToBufferOverflow (m : OverflowAllocation Request Buffer)
    (request : Request) : Prop :=
  m.integer.calculation.inScope request ∧ m.access.inScope request ∧
    m.needed request ≤ m.extentFromResult request (m.integer.exact request) ∧
      (m.integer.representation request).upper < m.integer.exact request ∧
        ∃ amount size offset,
          m.integer.calculation.produced request (some amount) ∧
          ¬ m.integer.calculation.correct request (some amount) ∧
          m.allocates request amount size ∧
          m.access.extent (m.target request) = size ∧ size < m.needed request ∧
          m.access.writes request (m.target request) offset ∧
          (size : Int) ≤ offset ∧ offset < (m.needed request : Int)

theorem overflowAllocationChain_implies_integerOverflow
    {m : OverflowAllocation Request Buffer} {request : Request}
    (h : IntegerOverflowToBufferOverflow m request) : IntegerOverflow m.integer request := by
  rcases h with ⟨scope, _, _, overflow, amount, _, _, produced, wrong, _⟩
  exact ⟨scope, overflow, some amount, produced, wrong⟩

theorem overflowAllocationChain_implies_incorrectCalculation
    {m : OverflowAllocation Request Buffer} {request : Request}
    (h : IntegerOverflowToBufferOverflow m request) :
    IncorrectCalculation m.integer.calculation request := by
  rcases h with ⟨scope, _, _, _, amount, size, _, produced, wrong, allocated, _⟩
  exact ⟨scope, some amount, .resourceManagement, produced, wrong,
    m.allocationConsumes request amount size allocated⟩

theorem overflowAllocationChain_implies_incorrectBufferSize
    {m : OverflowAllocation Request Buffer} {request : Request}
    (h : IntegerOverflowToBufferOverflow m request) : IncorrectBufferSize m.sizing request := by
  rcases h with ⟨scope, _, _, _, amount, size, _, produced, _, allocated, _, short, _⟩
  refine ⟨scope, (size : Int), ⟨size, ⟨amount, produced, allocated⟩, rfl⟩,
    ⟨rfl, size, ⟨amount, produced, allocated⟩, rfl⟩, ?_⟩
  change ¬ (m.needed request : Int) ≤ (size : Int)
  omega

theorem overflowAllocationChain_implies_outOfBoundsWrite
    {m : OverflowAllocation Request Buffer} {request : Request}
    (h : IntegerOverflowToBufferOverflow m request) : OutOfBoundsWrite m.access request := by
  rcases h with ⟨_, scope, _, _, _, size, offset, _, _, _, extent, _, write, beyond, _⟩
  refine ⟨scope, m.target request, offset, write, ?_⟩
  rw [extent]
  exact (bufferPosition_invalid_iff _ _).mpr (Or.inr beyond)

theorem sufficientAllocations_exclude_overflowAllocationChain
    {m : OverflowAllocation Request Buffer}
    (sufficient : ∀ request amount size, m.allocates request amount size → m.needed request ≤ size)
    (request : Request) : ¬ IntegerOverflowToBufferOverflow m request := by
  rintro ⟨_, _, _, _, amount, size, _, _, _, allocated, _, short, _⟩
  have := sufficient request amount size allocated
  omega

theorem overflowAllocationChain_changes_allocation_extent
    {m : OverflowAllocation Request Buffer} {request : Request}
    (h : IntegerOverflowToBufferOverflow m request) :
    ∃ amount size, m.allocates request amount size ∧
      m.extentFromResult request amount < m.extentFromResult request (m.integer.exact request) := by
  rcases h with ⟨_, _, corrected, _, amount, size, _, _, _, allocated, _, short, _⟩
  refine ⟨amount, size, allocated, ?_⟩
  have actual := m.allocationFollowsResult request amount size allocated
  omega

end CWE
