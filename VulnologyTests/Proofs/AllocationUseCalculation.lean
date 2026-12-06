import Vulnology.CWE.AllocationUseCalculation

namespace VulnologyTests.Proofs.AllocationUseCalculation

theorem case_682_consumed_allocation_operand : (
open CWE CWE.BufferSizeCalculation in ∀ {R B : Type} {calls : R → List (B × Nat)} {target : R → B} {needed : R → Nat} {r : R}, IncorrectCalculation (forMinimum calls target needed).calculation r ↔ IncorrectBufferSize (forMinimum calls target needed) r
) :=
@CWE.BufferSizeCalculation.incorrectCalculation_iff_size

end VulnologyTests.Proofs.AllocationUseCalculation
