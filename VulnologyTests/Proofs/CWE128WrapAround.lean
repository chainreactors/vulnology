import Vulnology.CWE.CWE128WrapAround

namespace VulnologyTests.Proofs.CWE128WrapAround

theorem case_128_to_682_refinement : (
open CWE in ∀ {Request : Type} {m : IntegerIncrement Request} {request : Request},
  WrapAroundError m request →
    (∀ (result : Option Int),
        m.integer.calculation.produced request result → ∃ use, m.integer.calculation.consumed request result use) →
      IncorrectCalculation m.integer.calculation request
) :=
@CWE.wrapAroundError_with_sensitive_use

end VulnologyTests.Proofs.CWE128WrapAround
