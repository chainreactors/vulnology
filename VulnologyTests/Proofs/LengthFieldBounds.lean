import Vulnology.CWE.LengthFieldBounds

namespace VulnologyTests.Proofs.LengthFieldBounds

theorem case_130_access_parent : (
open CWE in ∀ {I W V B : Type} {m : HandlingObservation I W V ParsedLength} {i} {access : BufferAccess I B} (target : I → W → ParsedLength → B), ImproperLengthParameterHandling m i → access.inScope i → (∀ w v p, m.observes i w v p → p.Mismatch → ¬ m.intended i v → access.extent (target i w p) = p.measured ∧ (p.measured : Int) < p.declared ∧ access.touches i (target i w p) (p.declared - 1)) → ImproperBufferBounds access i
) :=
by intro I W V B m i access target bad scope binding; exact CWE.ParsedLength.last_access_outside target bad scope binding

theorem case_130_no_buffer_access : (
open CWE in ∀ {I W V B : Type} {m : HandlingObservation I W V ParsedLength} {i} (a : BufferAccess I B), ImproperLengthParameterHandling m i → (∀ b off, ¬ a.touches i b off) → ¬ ImproperBufferBounds a i
) :=
by rintro I W V B m i a _ absent ⟨_, b, off, touched, _⟩; exact absent b off touched

end VulnologyTests.Proofs.LengthFieldBounds
