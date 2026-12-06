import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.BufferAccessRules

/-! ArrayId index validation composes the existing position validator with actual
array bounds and untrusted influence on the same calculated/used index. -/
namespace CWE

universe u v

structure ArrayIndexValidation (Input : Type u) (ArrayId : Type v) where
  index : IndexValidation Input ArrayId
  extent : ArrayId → Nat
  actualBounds : ∀ array position, index.admissible array position ↔
    BufferPositionValid (extent array) position
  untrustedInfluences : Input → Int → Prop
  calculatesOrUses : Input → ArrayId → Int → Prop

variable {Input : Type u} {ArrayId : Type v}

theorem ArrayIndexValidation.accepted_position_valid
    (m : ArrayIndexValidation Input ArrayId) {input : Input}
    (correct : m.index.validation.Correct input) (accepted : m.index.site.check input = some true) :
    BufferPositionValid (m.extent (m.index.target input)) (m.index.position input) :=
  (m.actualBounds _ _).mp (Decision.accepted_implies_property correct accepted)

theorem arrayIndexValidation_excludes_bufferBounds
    (m : ArrayIndexValidation Input ArrayId) (access : BufferAccess Input ArrayId)
    (checks : ∀ input, access.inScope input → m.index.validation.Correct input)
    (extents : ∀ array, m.extent array = access.extent array)
    (gate : ∀ input array position, access.inScope input →
      (access.reads input array position ∨ access.writes input array position) →
        array = m.index.target input ∧ position = m.index.position input ∧
          m.index.site.check input = some true)
    (input : Input) : ¬ ImproperBufferBounds access input := by
  have bounded : ∀ current array position, access.inScope current →
      (access.reads current array position ∨ access.writes current array position) →
        BufferPositionValid (access.extent array) position := by
    intro current array position scope used
    rcases gate current array position scope used with ⟨rfl, rfl, accepted⟩
    rw [← extents]
    exact m.accepted_position_valid (checks current scope) accepted
  exact boundedAccesses_exclude_improperBufferBounds
    (fun current array position scope used => bounded current array position scope (Or.inl used))
    (fun current array position scope used => bounded current array position scope (Or.inr used)) input

end CWE
