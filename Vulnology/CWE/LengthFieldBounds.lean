import Vulnology.CWE.LengthField
import Vulnology.CWE.CWE119BufferBounds

namespace CWE.ParsedLength

/-- The memory views require a real access to the associated buffer. Here the
observed read or write reaches the final position of an overstated length. -/
theorem last_access_outside {m : HandlingObservation I W V ParsedLength} {i}
    {access : BufferAccess I B} (target : I → W → ParsedLength → B)
    (bad : ImproperLengthParameterHandling m i) (scope : access.inScope i)
    (binding : ∀ w v p, m.observes i w v p → p.Mismatch → ¬ m.intended i v →
      access.extent (target i w p) = p.measured ∧ (p.measured : Int) < p.declared ∧
      access.touches i (target i w p) (p.declared - 1)) :
    ImproperBufferBounds access i := by
  obtain ⟨_, _, w, v, p, _, _, obs, mismatch, wrong⟩ := bad
  obtain ⟨extent, larger, touched⟩ := binding w v p obs mismatch wrong
  refine ⟨scope, target i w p, p.declared - 1, touched, ?_⟩
  rw [extent]
  exact (bufferPosition_invalid_iff _ _).mpr (Or.inr (by omega))

end CWE.ParsedLength
