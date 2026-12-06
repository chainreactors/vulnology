import Vulnology.Theories.StoredValueFlow

namespace CWE

/-- CWE-563: this assignment's stored value has no subsequent use before
replacement or scope exit. Reading a later version of the same variable does
not make this value live. No exploitation or security consequence is required. -/
def AssignmentWithoutUse {State Event Assignment Binding : Type}
    (m : StoredValueFlow State Event Assignment Binding) (assignment : Assignment) (binding : Binding) : Prop :=
  m.assigned assignment binding ∧ ¬ m.valueUsed assignment binding

end CWE
