import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CWE1045ChildWithoutOwnVirtualDestructor

namespace CWE

/-- An actual inheritance edge and a base that lacks an effective virtual destructor. -/
def ParentWithoutVirtualDestructor {Class : Type} [DecidableEq Class]
    (model : VirtualMembers.Model Class) (parent : Class) : Prop :=
  ∃ children ∈ model.hierarchy.directChildren parent, children ≠ [] ∧
    ∃ traits ∈ (model.traitsFor parent).toOption, traits.hasVirtualDestructor = false

instance {Class : Type} [DecidableEq Class] (model : VirtualMembers.Model Class) (parent : Class) :
    Decidable (ParentWithoutVirtualDestructor model parent) := by
  unfold ParentWithoutVirtualDestructor
  infer_instance

end CWE
