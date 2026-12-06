import Vulnology.CWE.FinalizerPublicPermissions

namespace VulnologyTests.Proofs.FinalizerPublicPermissions

theorem case_583_to_732 : (
open CWE in ∀ {E A R Op : Type} {d : FinalizerAccess}, PublicFinalizerInMobileCode d → ∀ (p : CriticalPermissions E A R Op) (e : E) (r : R) (who : A) (op : Op), p.assignment.inScope e → p.assignment.occurred e → p.assignment.target e = r → p.critical r → p.readOrModify op → (d.declaredPublic = true → p.assignment.actual e who r op) → (¬ p.assignment.intended e who r op) → IncorrectCriticalResourcePermissions p e
) :=
fun bad => CWE.FinalizerAccess.public_grant bad

theorem case_583_intended_grants : (
open CWE in ∃ (d : FinalizerAccess) (p : CriticalPermissions Unit Unit Unit Unit), PublicFinalizerInMobileCode d ∧ ¬ IncorrectCriticalResourcePermissions p ()
) :=
CWE.FinalizerAccess.public_with_intended_grants

end VulnologyTests.Proofs.FinalizerPublicPermissions
