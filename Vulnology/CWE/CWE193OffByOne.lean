import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation

/-! CWE-193, Base. The value is an actual minimum/maximum bound, calculated or
used, and differs from the approved bound by exactly one. -/
namespace CWE

abbrev OffByOne (m : BoundCalculation Request) (request : Request) : Prop :=
  m.calculation.inScope request ∧ ∃ value,
    (m.calculation.produced request value ∨ ∃ use, m.calculation.consumed request value use) ∧
      (value = m.expected request + 1 ∨ value = m.expected request - 1)

theorem offByOne_value_incorrect {m : BoundCalculation Request} {request : Request}
    {value : Int} (difference : value = m.expected request + 1 ∨ value = m.expected request - 1) :
    ¬ m.calculation.correct request value := by
  intro correct
  have equal := (m.correctBound request value).mp correct
  omega

end CWE
