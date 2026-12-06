import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput

namespace CWE.DirectInheritance

inductive DepthError (Class : Type) where
  | incompleteHierarchy (classId : Class)
  | missingDepth (classId : Class)
  deriving DecidableEq

/-- Count edges on the longest chain of immediate bases. Sibling parents
are alternative chains; a root has depth zero. -/
def Hierarchy.depth {Class : Type} [DecidableEq Class]
    (hierarchy : Hierarchy Class) (classId : Class) : Except (DepthError Class) Nat := do
  if !(decide (hierarchy.Complete classId)) then throw (.incompleteHierarchy classId)
  let depths ← hierarchy.classes.foldlM (fun prior child => do
    let maximum ← hierarchy.inheritance.foldlM (fun depth (derived, base) => do
      if derived != child then return depth
      let baseDepth ← CheckedInput.require (.missingDepth base) ((prior.find? fun row => row.1 == base).map Prod.snd)
      return max depth (baseDepth + 1)) 0
    return (child, maximum) :: prior) ([] : List (Class × Nat))
  CheckedInput.require (.missingDepth classId) ((depths.find? fun row => row.1 == classId).map Prod.snd)

end CWE.DirectInheritance

namespace CWE

/-- The maximum is a policy input; a failed measurement cannot prove excess. -/
def ClassWithExcessiveInheritanceDepth {Class : Type} [DecidableEq Class]
    (hierarchy : DirectInheritance.Hierarchy Class) (classId : Class) (approvedMaximum : Nat) : Prop :=
  ∃ depth ∈ (hierarchy.depth classId).toOption, approvedMaximum < depth

instance {Class : Type} [DecidableEq Class] (hierarchy : DirectInheritance.Hierarchy Class)
    (classId : Class) (approvedMaximum : Nat) : Decidable (ClassWithExcessiveInheritanceDepth hierarchy classId approvedMaximum) := by
  unfold ClassWithExcessiveInheritanceDepth
  infer_instance

end CWE
