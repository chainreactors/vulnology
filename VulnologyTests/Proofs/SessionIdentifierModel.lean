import Vulnology.CWE.SessionIdentifierModel

namespace VulnologyTests.Proofs.SessionIdentifierModel

theorem case_384_to_1462_protected_use_of_the_resolved_session : (
open CWE in ∀ {O S I D A T N U Q E : Type} (m : SessionIdentifierBinding O S I D A T N U)
    (manager : SessionManagement O S I D A T Q E) (eventOf : O → E) origin link creation use,
  m.lifecycle = manager.lifecycle →
  (∀ s i, m.lifecycle.AuthenticatedSession creation s i → m.resolved use = some s →
    m.protectedEffect use s i → manager.lifecycle.userRelated s ∧ manager.inScope s ∧
    ∃ before after, manager.Reaches s before (eventOf use) after ∧
      (manager.contract before (eventOf use) after → m.lifecycle.authentication.legitimate creation (m.actor use) i)) →
  SessionFixation m origin link creation use → ImproperSessionManagement manager creation
) :=
by
  intro O S I D A T N U Q E m manager eventOf origin link creation use same interpret bad
  obtain ⟨_, s, i, _, _, _, _, _, _, _, authenticated, _, unentitled, _, resolved, effect⟩ := bad.binding
  obtain ⟨related, scope, before, after, reached, authorized⟩ := interpret s i authenticated resolved effect
  exact manager.violation_at_transition (same ▸ authenticated.1) related scope reached
    (fun ok => unentitled (authorized ok))

end VulnologyTests.Proofs.SessionIdentifierModel
