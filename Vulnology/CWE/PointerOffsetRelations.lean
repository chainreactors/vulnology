import Vulnology.CWE.PointerOffsetModel
import Vulnology.CWE.BufferAccessRules

namespace CWE

/-- A catalogue relation does not manufacture an access from pointer formation.
The bridge requires the same actual access and an aligned intended boundary. -/
theorem outOfRangeOffset_with_access_implies_improperBounds
    {m : PointerOffset Occurrence Pointer} {access : BufferAccess Occurrence Buffer} {occurrence}
    (wrong : OutOfRangePointerOffset m occurrence)
    (scope : access.inScope occurrence)
    (binding : Pointer → Buffer)
    (touch : ∀ pointer amount stride, m.advances occurrence pointer amount stride →
      m.validBase occurrence pointer →
      access.reads occurrence (binding pointer) (m.target pointer amount stride) ∨
        access.writes occurrence (binding pointer) (m.target pointer amount stride))
    (aligned : ∀ pointer offset, BufferPositionValid (access.extent (binding pointer)) offset →
      m.permitted occurrence pointer offset) : ImproperBufferBounds access occurrence := by
  rcases wrong with ⟨_, pointer, amount, stride, actual, valid, outside⟩
  exact ⟨scope, binding pointer, m.target pointer amount stride, touch pointer amount stride actual valid,
    fun inside => outside (aligned pointer _ inside)⟩

end CWE
