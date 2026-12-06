import Vulnology.CWE.PointerOriginBounds

namespace VulnologyTests.Proofs.PointerOriginBounds

theorem case_822_to_119 : (
open CWE CWE.PointerOrigin in ∀ {O S V P B : Type} {m : Flow O S V P} {b : BufferAccess O B} {o}, UntrustedPointerDereference m o → b.inScope o → (∀ s v p k, m.received o s v → m.untrusted o s v → m.converted o v p → m.used o p k → ∃ buf i, b.touches o buf i ∧ ¬ BufferPositionValid (b.extent buf) i) → ImproperBufferBounds b o
) :=
CWE.PointerOrigin.to_119

theorem case_822_in_bounds : (
open CWE CWE.PointerOrigin in UntrustedPointerDereference (Observation.flow ⟨((),()), true, some ((),()), some ((),.read)⟩) () ∧ ¬ ImproperBufferBounds firstByte ()
) :=
CWE.PointerOrigin.bounded_origin

end VulnologyTests.Proofs.PointerOriginBounds
