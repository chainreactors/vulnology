import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.CWE277InheritedPermissions

/-! CWE-278, Variant. Insecure grants are actually inherited without user
awareness or involvement. A faithful copy may have this defect; incorrect
preservation, a product-defined template and new-object creation are not required. -/
namespace CWE

abbrev InsecurePreservedInheritedPermissions
    (m : InheritedPermissions Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧
    ¬ m.userAware event ∧ ¬ m.userInvolved event ∧
      ∃ actor action, m.sourcePermissions event actor action ∧ m.propagated event actor action ∧
        m.assignment.UnintendedGrant event actor action

end CWE
