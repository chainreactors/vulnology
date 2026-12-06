import Vulnology.CWE.GenerationRead
import Vulnology.CWE.CWE119BufferBounds

namespace CWE.PointerValidity

/-- Under the host's zero-extent interpretation of an invalid lifetime, an
actual access through that pointer touches an inadmissible position. -/
theorem expired_empty_extent {p : PointerValidity R T P} {pointer current}
    {m : BufferAccess T B} (buffer : R → B)
    (expired : ExpiredPointerDereference p pointer current)
    (scope : m.inScope current)
    (access : p.dereferences pointer current → ∃ offset, m.touches current (buffer (p.target pointer)) offset)
    (retired : ¬ p.valid pointer current → m.extent (buffer (p.target pointer)) = 0) :
    ImproperBufferBounds m current := by
  obtain ⟨offset, touched⟩ := access expired.2.1
  refine ⟨scope, _, offset, touched, ?_⟩
  rw [retired expired.2.2.1]
  unfold BufferPositionValid
  omega

end CWE.PointerValidity

namespace CWE.ResourceTrace.GenerationRead

/-- The declared one-cell spatial range remains [0,1) in both generations. -/
def oneCell (via : Option Nat) : BufferAccess (Fin 4) Nat where
  inScope _ := True
  extent _ := 1
  reads t gen offset := t = current ∧ via = some gen ∧ offset = 0
  writes _ _ _ := False

theorem stale_inside_declared_extent (old : Nat) :
    expired old (some old) old ∧ ¬ ImproperBufferBounds (oneCell (some old)) current := by
  refine ⟨(old_iff _ _).mpr rfl, ?_⟩
  rintro ⟨_, _, offset, read | write, outside⟩
  · obtain ⟨_, _, rfl⟩ := read
    exact outside (by unfold BufferPositionValid; decide : BufferPositionValid 1 0)
  · exact write.elim

end CWE.ResourceTrace.GenerationRead
