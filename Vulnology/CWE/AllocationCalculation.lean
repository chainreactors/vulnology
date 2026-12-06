import Vulnology.CWE.CWE131BufferSize
import Vulnology.CWE.CWE682IncorrectCalculation

namespace CWE.BufferSizeCalculation

theorem wrong_size_used_for_allocation {m : BufferSizeCalculation R B} {r : R}
    (wrong : IncorrectBufferSize m r)
    (used : ∀ size, m.forAllocation r (m.target r) size → m.calculation.consumed r size .resourceManagement) :
    IncorrectCalculation m.calculation r := by
  obtain ⟨scope, size, produced, allocated, incorrect⟩ := wrong
  exact ⟨scope, size, .resourceManagement, produced, incorrect, used size allocated⟩

end CWE.BufferSizeCalculation
