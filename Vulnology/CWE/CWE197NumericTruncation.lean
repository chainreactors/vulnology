import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE681NumericConversion

/-! CWE-197, Base. A narrowing primitive cast actually loses data and is
incorrect for this conversion policy. Bit width alone does not prove loss. -/
namespace CWE

abbrev NumericTruncation (m : NumericConversion Request Value) (request : Request) : Prop :=
  m.calculation.inScope request ∧ m.targetBits request < m.sourceBits request ∧
    ∃ result, m.calculation.produced request result ∧
      ¬ m.preservesData request result ∧ ¬ m.calculation.correct request result

theorem numericTruncation_implies_incorrectNumericConversion
    {m : NumericConversion Request Value} {request : Request} (h : NumericTruncation m request) :
    IncorrectNumericConversion m request := by
  rcases h.2.2 with ⟨result, produced, _, wrong⟩
  exact ⟨h.1, result, produced, wrong⟩

end CWE
