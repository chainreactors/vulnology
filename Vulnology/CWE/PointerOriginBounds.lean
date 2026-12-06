import Vulnology.CWE.PointerOrigin
import Vulnology.CWE.CWE119BufferBounds

namespace CWE.PointerOrigin

theorem to_119 {m : Flow O S V P} {b : BufferAccess O B} {o}
    (bad : UntrustedPointerDereference m o) (scope : b.inScope o)
    (address : ∀ s v p k, m.received o s v → m.untrusted o s v → m.converted o v p → m.used o p k →
      ∃ buf i, b.touches o buf i ∧ ¬ BufferPositionValid (b.extent buf) i) :
    ImproperBufferBounds b o := by
  obtain ⟨s, v, p, k, src, trust, converted, used⟩ := bad
  exact ⟨scope, address s v p k src trust converted used⟩

/-- The logical read is within its one-element buffer. Its operand's origin
can independently violate the pointer-use contract. -/
def firstByte : BufferAccess Unit Unit :=
  ⟨fun _ => True, fun _ => 1, fun _ _ i => i = 0, fun _ _ _ => False⟩

theorem bounded_origin :
    UntrustedPointerDereference (Observation.flow ⟨((),()), true, some ((),()), some ((), .read)⟩) () ∧
    ¬ ImproperBufferBounds firstByte () := by
  refine ⟨⟨(), (), (), .read, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, i, (h | h), bad⟩
  · subst i
    exact bad (show BufferPositionValid 1 0 by constructor <;> decide)
  · exact h

end CWE.PointerOrigin
