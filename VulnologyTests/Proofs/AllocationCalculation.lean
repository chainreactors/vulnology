import Vulnology.CWE.AllocationCalculation

namespace VulnologyTests.Proofs.AllocationCalculation

theorem case_131_used_size_parent : (
open CWE in ∀ {R B : Type} {m : BufferSizeCalculation R B} {r : R}, IncorrectBufferSize m r → (∀ size, m.forAllocation r (m.target r) size → m.calculation.consumed r size .resourceManagement) → IncorrectCalculation m.calculation r
) :=
@CWE.BufferSizeCalculation.wrong_size_used_for_allocation

theorem case_131_unconsumed_size : (
open CWE in ∀ {R B : Type} (m : BufferSizeCalculation R B) (r : R), (∀ size use, ¬ m.calculation.consumed r size use) → ¬ IncorrectCalculation m.calculation r
) :=
by rintro R B m r unused ⟨_, size, use, _, _, consumed⟩; exact unused size use consumed

end VulnologyTests.Proofs.AllocationCalculation
