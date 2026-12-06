import Vulnology.CWE.AllocationOperands
import Vulnology.CWE.AllocationCalculation

namespace CWE.BufferSizeCalculation

/-- The recorded operand is both the produced size and the value actually
consumed by the allocation of this target. The minimum is supplied separately. -/
theorem incorrectCalculation_iff_size {calls : R → List (B × Nat)} {target : R → B}
    {needed : R → Nat} {r : R} :
    IncorrectCalculation (forMinimum calls target needed).calculation r ↔
      IncorrectBufferSize (forMinimum calls target needed) r := by
  constructor
  · rintro ⟨scope, size, _, produced, wrong, used⟩
    exact ⟨scope, size, produced, used.2, wrong⟩
  · intro short
    exact wrong_size_used_for_allocation short (fun _ allocated => ⟨rfl, allocated⟩)

end CWE.BufferSizeCalculation
