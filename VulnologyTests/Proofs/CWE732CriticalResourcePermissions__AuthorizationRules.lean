import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.CWE732CriticalResourcePermissions__AuthorizationRules

theorem case_732_to_285_assigned_grant_controls_the_required_access_check : (
open CWE in ∀ {E A R K : Type} (m : CriticalPermissions E A R K) (auth : Authorization (E × A × R × K)) e,
  (∀ a k, m.assignment.inScope e → m.assignment.occurred e → m.critical (m.assignment.target e) → m.readOrModify k →
    auth.Applies (e,a,m.assignment.target e,k)) →
  (∀ a r k, auth.access.intended (e,a,r,k) → m.assignment.intended e a r k) →
  (∀ a r k, m.assignment.actual e a r k → auth.check (e,a,r,k) ≠ some false) →
  IncorrectCriticalResourcePermissions m e → ∃ a k, m.assignment.UnintendedGrant e a k ∧
    ImproperAuthorization auth (e,a,m.assignment.target e,k)
) :=
by
  intro E A R K m auth e applies policy controls
  rintro ⟨scope, actual, critical, a, k, sensitive, granted, denied⟩
  exact ⟨a, k, ⟨granted, denied⟩, CWE.improperAuthorization_of_unentitled_without_denial
    (applies a k scope actual critical sensitive) (fun allowed => denied (policy a _ k allowed))
    (controls a _ k granted)⟩

end VulnologyTests.Proofs.CWE732CriticalResourcePermissions__AuthorizationRules
