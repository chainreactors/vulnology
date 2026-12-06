import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.CWE276DefaultPermissions

/-! CWE-277, Variant. A product-defined permission source is actually inherited
by an object it creates, and an unintended grant from that source survives in
the target. Equal permission values alone do not prove propagation. -/
namespace CWE

abbrev InsecureInheritedPermissions
    (m : InheritedPermissions Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧ m.productDefined event ∧ m.created event ∧
    ∃ actor action, m.sourcePermissions event actor action ∧ m.propagated event actor action ∧
      m.assignment.UnintendedGrant event actor action

end CWE
