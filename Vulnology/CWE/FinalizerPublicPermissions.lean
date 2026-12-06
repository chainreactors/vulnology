import Vulnology.CWE.PublicFinalizer
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE.FinalizerAccess

theorem public_grant {E A R Op : Type} {d : FinalizerAccess}
    (bad : PublicFinalizerInMobileCode d) (p : CriticalPermissions E A R Op)
    (e : E) (r : R) (who : A) (op : Op) (scope : p.assignment.inScope e)
    (occurred : p.assignment.occurred e) (same : p.assignment.target e = r) (critical : p.critical r)
    (effect : p.readOrModify op) (grants : d.declaredPublic = true → p.assignment.actual e who r op)
    (unintended : ¬ p.assignment.intended e who r op) : IncorrectCriticalResourcePermissions p e := by
  refine ⟨scope, occurred, same ▸ critical, who, op, effect, ?_⟩
  unfold PermissionAssignment.UnintendedGrant
  rw [same]
  exact ⟨grants bad.2.2, unintended⟩

theorem intended_grants {E A R Op : Type} {d : FinalizerAccess}
    (bad : PublicFinalizerInMobileCode d) (p : CriticalPermissions E A R Op) (e : E)
    (allowed : ∀ a op, p.assignment.actual e a (p.assignment.target e) op →
      p.assignment.intended e a (p.assignment.target e) op) :
    PublicFinalizerInMobileCode d ∧ ¬ IncorrectCriticalResourcePermissions p e :=
  ⟨bad, intendedGrants_exclude_criticalPermissionFailure allowed⟩

theorem public_with_intended_grants :
    ∃ (d : FinalizerAccess) (p : CriticalPermissions Unit Unit Unit Unit),
      PublicFinalizerInMobileCode d ∧ ¬ IncorrectCriticalResourcePermissions p () := by
  let p : CriticalPermissions Unit Unit Unit Unit :=
    ⟨⟨fun _ => True, fun _ => True, fun _ => (), fun _ => .installation,
      fun _ _ _ _ => True, fun _ _ _ _ => True⟩, fun _ => True, fun _ => True⟩
  exact ⟨⟨true, true, true⟩, p, ⟨rfl, rfl, rfl⟩,
    intendedGrants_exclude_criticalPermissionFailure (fun _ _ _ => trivial)⟩

end CWE.FinalizerAccess
