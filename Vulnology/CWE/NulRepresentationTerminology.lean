import Vulnology.CWE.NulRepresentation
import Vulnology.CWE.ObservedBound

namespace CWE.NulRepresentation

/-- The historical off-by-one use of the name has its own bound and arithmetic evidence. -/
theorem correct_bound (bound : Int) : NullByteInteractionError changed.model () ∧
    ¬ OffByOne (BoundCalculation.observed bound bound none) () := by
  refine ⟨by decide,fun h => ?_⟩
  have diff := (BoundCalculation.observed_iff ..).mp h
  omega

end CWE.NulRepresentation
