import Vulnology.CWE.ClassRelations
import Vulnology.CWE.DirectInheritance

namespace CWE

/-- A reference from a parent class into a strict descendant's class, methods
or members. Ancestor computation requires a complete acyclic hierarchy. -/
def ParentClassWithReferencesToChildClass {Class Site : Type} [DecidableEq Class]
    (hierarchy : DirectInheritance.Hierarchy Class) (references : List (ClassRelations.Reference Class Site))
    (parent : Class) : Prop :=
  ∃ reference ∈ references, reference.owner = parent ∧
    ∃ ancestors ∈ hierarchy.ancestors reference.target, parent ∈ ancestors

instance {Class Site : Type} [DecidableEq Class]
    (hierarchy : DirectInheritance.Hierarchy Class) (references : List (ClassRelations.Reference Class Site))
    (parent : Class) : Decidable (ParentClassWithReferencesToChildClass hierarchy references parent) := by
  unfold ParentClassWithReferencesToChildClass
  infer_instance

end CWE
