import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation

/-! CWE-191, Base. The actual subtraction drops below the representable minimum
and produces an incorrect value; signed and unsigned ranges share this model. -/
namespace CWE

abbrev IntegerUnderflow (m : IntegerSubtraction Request) (request : Request) : Prop :=
  m.integer.calculation.inScope request ∧
    m.left request - m.right request < (m.integer.representation request).lower ∧
      ∃ result, m.integer.calculation.produced request (some result) ∧
        result ≠ m.integer.exact request ∧ ¬ m.integer.calculation.correct request (some result)

theorem integerUnderflow_below_minimum
    {m : IntegerSubtraction Request} {request : Request} (h : IntegerUnderflow m request) :
    m.integer.exact request < (m.integer.representation request).lower := by
  rw [m.exactSubtraction]
  exact h.2.1

end CWE
