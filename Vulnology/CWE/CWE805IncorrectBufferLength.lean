import Vulnology.CWE.SequentialBufferAccess
import Vulnology.CWE.CWE119BufferBounds

namespace CWE

/-- An incorrect length admits an actual out-of-bounds access that the
independently approved length would exclude in this same traversal.
Other address defects may coexist; this attributes the selected access. -/
abbrev IncorrectBufferAccessLength (m : SequentialBufferAccess Request Buffer Operation) (request : Request) : Prop :=
  m.access.inScope request ∧ ∃ operation buffer traversal index intended,
    m.performs request operation buffer traversal index ∧
    ¬ m.approvedLength request operation buffer traversal.length ∧
    m.approvedLength request operation buffer intended ∧ intended ≤ index ∧
    ¬ BufferPositionValid (m.access.extent buffer) (traversal.position index)

theorem incorrectBufferLength_implies_improperBounds
    {m : SequentialBufferAccess Request Buffer Operation} {request}
    (wrong : IncorrectBufferAccessLength m request) : ImproperBufferBounds m.access request := by
  rcases wrong with ⟨scope, operation, buffer, traversal, index, _, actual, _, _, _, outside⟩
  exact ⟨scope, buffer, traversal.position index, m.actualAccess _ _ _ _ _ actual, outside⟩

/-- Correction excludes this actual iteration, preserving the operation,
buffer and original address calculation; it need not repair other defects. -/
theorem incorrectBufferLength_has_same_access_excluded_by_correction
    {m : SequentialBufferAccess Request Buffer Operation} {request}
    (wrong : IncorrectBufferAccessLength m request) :
    ∃ operation buffer traversal index intended,
      m.performs request operation buffer traversal index ∧
      m.approvedLength request operation buffer intended ∧
      index < traversal.length ∧ ¬ index < intended := by
  rcases wrong with ⟨_, operation, buffer, traversal, index, intended, actual, _, approved, excluded, _⟩
  exact ⟨operation, buffer, traversal, index, intended, actual, approved,
    m.withinLength _ _ _ _ _ actual, by omega⟩

theorem approvedActualLengths_exclude_incorrectBufferAccessLength
    {m : SequentialBufferAccess Request Buffer Operation} {request}
    (approved : ∀ operation buffer traversal index, m.performs request operation buffer traversal index →
      m.approvedLength request operation buffer traversal.length) :
    ¬ IncorrectBufferAccessLength m request := by
  rintro ⟨_, operation, buffer, traversal, index, _, actual, wrong, _⟩
  exact wrong (approved _ _ _ _ actual)

theorem boundedActualAccesses_exclude_incorrectBufferAccessLength
    {m : SequentialBufferAccess Request Buffer Operation} {request}
    (bounded : ¬ ImproperBufferBounds m.access request) : ¬ IncorrectBufferAccessLength m request :=
  fun wrong => bounded (incorrectBufferLength_implies_improperBounds wrong)

end CWE
