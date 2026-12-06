import Vulnology.CWE.CompressedInput
import Vulnology.CWE.ResourceAmplification

namespace CWE.CompressedIntake

/-- The charged quantity belongs to this input's observed outcome. -/
theorem to_exchange {m : CompressedIntake I O} {p : CompressionReview} {x : ResourceExchange (I × O) R W}
    (charge : I → O → ResourceImpact R)
    (effect : ∀ i s o, m.mishandled p i s o → x.unbalanced (i,o) (charge i o))
    (h : ImproperHandlingOfHighlyCompressedData m p) : AsymmetricResourceConsumption x := by
  obtain ⟨i,s,o,bad⟩ := h
  exact ⟨(i,o), charge i o, effect i s o bad⟩

end CWE.CompressedIntake
