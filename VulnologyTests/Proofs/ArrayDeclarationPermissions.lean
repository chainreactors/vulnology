import Vulnology.CWE.ArrayDeclarationPermissions

namespace VulnologyTests.Proofs.ArrayDeclarationPermissions

theorem case_582_to_732 : (
open CWE in ∀ {C O I V E A R B : Type} {f : ReferenceField C O I V} {p : CriticalPermissions E A R B} {e : E} (decl : ArrayDeclaredPublicFinalAndStatic f) (scope : p.assignment.inScope e) (assigned : f.classConstant → p.assignment.occurred e) (critical : p.critical (p.assignment.target e)) (grant : f.visibility = some .publicAccess → f.arrayType = true → ∃ a b, p.readOrModify b ∧ p.assignment.UnintendedGrant e a b), IncorrectCriticalResourcePermissions p e
) :=
fun decl scope assigned critical grant => CWE.ReferenceField.array_to_permissions decl scope assigned critical grant

end VulnologyTests.Proofs.ArrayDeclarationPermissions
