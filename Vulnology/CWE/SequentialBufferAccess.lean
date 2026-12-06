import Vulnology.CWE.BufferBounds
import Vulnology.CWE.BufferTraversal

namespace CWE

/-- Each actual access retains its operation, buffer lifetime, traversal and
iteration identity. Selecting a length alone never establishes an access. -/
structure SequentialBufferAccess (Request : Type u) (Buffer : Type v) (Operation : Type w) where
  access : BufferAccess Request Buffer
  performs : Request → Operation → Buffer → BufferTraversal → Nat → Prop
  withinLength : ∀ request operation buffer traversal index,
    performs request operation buffer traversal index → index < traversal.length
  actualAccess : ∀ request operation buffer traversal index,
    performs request operation buffer traversal index → access.touches request buffer (traversal.position index)
  approvedLength : Request → Operation → Buffer → Nat → Prop

end CWE
