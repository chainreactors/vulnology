import Vulnology.CWE.CalculationCore
import Vulnology.CWE.PointerScalingCWE468

/-! CWE-469, Base, Draft. A real subtraction used to determine size has
operands from distinct memory chunks/lifetime instances. It need not produce a
fabricated numeric result when the chosen language declares it undefined. -/
namespace CWE

abbrev PointerSubtractionAcrossChunks (m : PointerSubtraction Occurrence Pointer Allocation)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ left right, m.subtracts occurrence left right ∧
    m.determinesSize occurrence left right ∧ m.allocation left ≠ m.allocation right

theorem sameChunkSizeSubtraction_excludes_469
    {m : PointerSubtraction Occurrence Pointer Allocation} {occurrence}
    (same : ∀ left right, m.subtracts occurrence left right → m.determinesSize occurrence left right →
      m.allocation left = m.allocation right) :
    ¬ PointerSubtractionAcrossChunks m occurrence := by
  rintro ⟨_, left, right, actual, size, different⟩
  exact different (same left right actual size)

end CWE
