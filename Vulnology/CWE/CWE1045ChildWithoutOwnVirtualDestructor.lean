import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.VirtualMembers

namespace CWE

/-- ASCRM-RLB-17 compares an ancestor's virtual destructor to the child's own
source declaration. This does not claim the child lacks inherited virtuality. -/
def ChildWithoutOwnVirtualDestructor {Class : Type} [DecidableEq Class]
    (model : VirtualMembers.Model Class) (child parent : Class) : Prop :=
  ∃ parents ∈ model.hierarchy.ancestors child, parent ∈ parents ∧
    (∃ traits ∈ (model.traitsFor parent).toOption, traits.hasVirtualDestructor = true) ∧
    ∃ traits ∈ (model.traitsFor child).toOption, traits.declaresVirtualDestructor = false

instance {Class : Type} [DecidableEq Class] (model : VirtualMembers.Model Class) (child parent : Class) :
    Decidable (ChildWithoutOwnVirtualDestructor model child parent) := by
  unfold ChildWithoutOwnVirtualDestructor
  infer_instance

end CWE
