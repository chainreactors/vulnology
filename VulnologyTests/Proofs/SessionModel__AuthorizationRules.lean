import Vulnology.CWE.SessionModel
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.SessionModel__AuthorizationRules

theorem case_1462_to_284_lifecycle_transition_grants_protected_access : (
open CWE in ∀ {O S I D A T Q E R : Type} (m : SessionManagement O S I D A T Q E)
    (access : AccessControl R) (request : S → Q → E → Q → R) creation,
  (∀ s q e next, m.inScope s → m.Reaches s q e next →
    access.inScope (request s q e next) ∧ access.effective (request s q e next)) →
  (∀ s q e next, m.session e = some s → access.intended (request s q e next) → m.contract q e next) →
  ImproperSessionManagement m creation → ∃ s q e next, m.lifecycle.created creation s ∧ m.Reaches s q e next ∧
    ImproperAccessControl access (request s q e next)
) :=
by
  intro O S I D A T Q E R m access request creation grants approved
  rintro ⟨s, trace, q, e, next, created, _, scope, run, bound, actual, rejected⟩
  have reached : m.Reaches s q e next := ⟨⟨trace, run⟩, bound, actual⟩
  obtain ⟨inScope, effective⟩ := grants s q e next scope reached
  exact ⟨s, q, e, next, created, reached, CWE.unauthorizedAccess_implies_improperAccessControl
    ⟨inScope, fun allowed => rejected (approved s q e next bound allowed), effective⟩⟩

end VulnologyTests.Proofs.SessionModel__AuthorizationRules
