import Vulnology.CWE.DirectInheritance

namespace CWE

/-- Count distinct immediate derived classes; indirect descendants and
repeated representations of an edge do not add another child. -/
def ClassWithExcessiveChildClasses {Class : Type} [DecidableEq Class]
    (hierarchy : DirectInheritance.Hierarchy Class) (base : Class) (approvedMaximum : Nat) : Prop :=
  ∃ children ∈ hierarchy.directChildren base, approvedMaximum < children.length

instance {Class : Type} [DecidableEq Class] (hierarchy : DirectInheritance.Hierarchy Class) (base : Class)
    (approvedMaximum : Nat) : Decidable (ClassWithExcessiveChildClasses hierarchy base approvedMaximum) := by
  unfold ClassWithExcessiveChildClasses
  infer_instance

end CWE
