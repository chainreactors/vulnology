import Vulnology.CWE.CalculationCore
import Vulnology.CWE.PointerSizeCWE467

/-! CWE-468, Base, Incomplete. Actual implicit pointer scaling uses the wrong
units under the independently approved intended scale. Coincidental arithmetic
agreement on zero does not establish a correct units contract. Numeric error
attribution needs an additional result/contract argument. -/
namespace CWE

abbrev IncorrectPointerScaling (m : PointerScaling Occurrence Pointer)
    (occurrence : Occurrence) : Prop :=
  m.calculation.inScope occurrence ∧ ∃ pointer amount stride result,
    m.scaled occurrence pointer amount stride result ∧
    stride ≠ m.intendedStride occurrence pointer amount

theorem intendedPointerScales_exclude_468
    {m : PointerScaling Occurrence Pointer} {occurrence}
    (correct : ∀ pointer amount stride result, m.scaled occurrence pointer amount stride result →
      stride = m.intendedStride occurrence pointer amount) :
    ¬ IncorrectPointerScaling m occurrence := by
  rintro ⟨_, pointer, amount, stride, result, actual, wrong⟩
  exact wrong (correct pointer amount stride result actual)

end CWE
