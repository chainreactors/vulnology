import Vulnology.CWE.PublicFinalArray
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE.ReferenceField

theorem array_to_permissions {f : ReferenceField C O I V} {p : CriticalPermissions E A R B} {e : E}
    (decl : ArrayDeclaredPublicFinalAndStatic f) (scope : p.assignment.inScope e)
    (assigned : f.classConstant → p.assignment.occurred e) (critical : p.critical (p.assignment.target e))
    (grant : f.visibility = some .publicAccess → f.arrayType = true →
      ∃ a b, p.readOrModify b ∧ p.assignment.UnintendedGrant e a b) : IncorrectCriticalResourcePermissions p e :=
  ⟨scope,assigned decl.2.1,critical,grant decl.1 decl.2.2⟩

end CWE.ReferenceField
