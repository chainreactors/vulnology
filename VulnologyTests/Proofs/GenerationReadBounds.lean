import Vulnology.CWE.GenerationReadBounds

namespace VulnologyTests.Proofs.GenerationReadBounds

theorem case_825_buffer_parent : (
open CWE in ∀ {R T P B : Type} {p : PointerValidity R T P} {ptr now} {m : BufferAccess T B} (buffer : R → B),
   ExpiredPointerDereference p ptr now → m.inScope now →
   (p.dereferences ptr now → ∃ i, m.touches now (buffer (p.target ptr)) i) →
   (¬ p.valid ptr now → m.extent (buffer (p.target ptr)) = 0) → ImproperBufferBounds m now
) :=
CWE.PointerValidity.expired_empty_extent

theorem case_825_in_range_stale : (
open CWE CWE.ResourceTrace.GenerationRead in ∀ old, expired old (some old) old ∧ ¬ ImproperBufferBounds (oneCell (some old)) current
) :=
CWE.ResourceTrace.GenerationRead.stale_inside_declared_extent

end VulnologyTests.Proofs.GenerationReadBounds
