import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation

/-! CWE-190, Base. CWE distinguishes exceeding the upper limit from subtraction
underflow. Approved modular arithmetic or checked rejection is not incorrect. -/
namespace CWE

abbrev IntegerOverflow (m : IntegerCalculation Request) (request : Request) : Prop :=
  m.calculation.inScope request ∧ (m.representation request).upper < m.exact request ∧
    ∃ result, m.calculation.produced request result ∧ ¬ m.calculation.correct request result

theorem integerOverflow_implies_incorrectCalculation
    {m : IntegerCalculation Request} {request : Request} (h : IntegerOverflow m request)
    (used : ∀ result, m.calculation.produced request result →
      ∃ use, m.calculation.consumed request result use) :
    IncorrectCalculation m.calculation request := by
  rcases h.2.2 with ⟨result, produced, wrong⟩
  rcases used result produced with ⟨use, consumed⟩
  exact ⟨h.1, result, use, produced, wrong, consumed⟩

end CWE
