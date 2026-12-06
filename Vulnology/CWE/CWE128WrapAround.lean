import Vulnology.CWE.IntegerIncrement
import Vulnology.CWE.CWE190IntegerOverflow

namespace CWE

/-- CWE-128: an actual positive increment crosses the type maximum and produces
an unintended cyclic or known undefined result. Scope and correctness remain
independent of the observed implementation. -/
abbrev WrapAroundError (m : IntegerIncrement Request) (request : Request) : Prop :=
  m.integer.calculation.inScope request ∧ m.incremented request ∧
    (m.integer.representation request).Contains (m.before request) ∧ 0 < m.amount request ∧
    (m.integer.representation request).upper < m.integer.exact request ∧
    ∃ result, m.integer.calculation.produced request result ∧ m.WrappedResult request result ∧
      ¬ m.integer.calculation.correct request result

theorem wrapAroundError_has_upper_overflow {m : IntegerIncrement Request} {request}
    (actual : WrapAroundError m request) : IntegerOverflow m.integer request := by
  rcases actual with ⟨scope, _, _, _, above, result, produced, _, wrong⟩
  exact ⟨scope, above, result, produced, wrong⟩

/-- The catalogue parent additionally requires actual sensitive consumption.
This bridge preserves that requirement rather than manufacturing a use. -/
theorem wrapAroundError_with_sensitive_use {m : IntegerIncrement Request} {request}
    (actual : WrapAroundError m request)
    (used : ∀ result, m.integer.calculation.produced request result →
      ∃ use, m.integer.calculation.consumed request result use) :
    IncorrectCalculation m.integer.calculation request :=
  integerOverflow_implies_incorrectCalculation (wrapAroundError_has_upper_overflow actual) used

theorem approvedIncrementResults_exclude_wrapAroundError {m : IntegerIncrement Request} {request}
    (approved : ∀ result, m.integer.calculation.produced request result →
      m.integer.calculation.correct request result) : ¬ WrapAroundError m request := by
  rintro ⟨_, _, _, _, _, result, produced, _, wrong⟩
  exact wrong (approved result produced)

end CWE
