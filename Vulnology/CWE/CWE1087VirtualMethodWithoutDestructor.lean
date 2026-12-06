import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CWE1079BaseWithoutVirtualDestructor

namespace CWE

/-- With no virtual destructor, a class with any virtual function must have
an ordinary virtual method. There need not be a derived class. -/
def VirtualMethodWithoutVirtualDestructor {Class : Type} [DecidableEq Class]
    (model : VirtualMembers.Model Class) (classId : Class) : Prop :=
  model.hierarchy.Complete classId ∧ ∃ traits ∈ (model.traitsFor classId).toOption,
    traits.hasVirtualFunction = true ∧ traits.hasVirtualDestructor = false

instance {Class : Type} [DecidableEq Class] (model : VirtualMembers.Model Class) (classId : Class) :
    Decidable (VirtualMethodWithoutVirtualDestructor model classId) := by
  unfold VirtualMethodWithoutVirtualDestructor
  infer_instance

end CWE
