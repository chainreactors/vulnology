import Vulnology.CWE.EndpointRestrictionAccess

namespace VulnologyTests.Proofs.EndpointRestrictionAccess

theorem case_923_peer_access_aligned : (
open CWE in ∀ {O C P : Type} {m : EndpointRestriction O C P} {o : O} (a : AccessControl (C × P)), (∀ c, m.established o c → m.protectedOperation o c → ∀ p, a.inScope (c,p)) → (∀ c p, a.intended (c,p) → m.intended o c p) → (∀ c p, m.admits o c p → a.effective (c,p)) → ImproperRestrictionOfChannelToIntendedEndpoints m o → ∃ r, ImproperAccessControl a r
) :=
by apply CWE.wrong_peer_access_implies_284

theorem case_923_both_services_allowed : (
open CWE in ∃ (m : EndpointRestriction Unit Unit Bool) (access : AccessControl Bool), ImproperRestrictionOfChannelToIntendedEndpoints m () ∧ ∀ r, ¬ ImproperAccessControl access r
) :=
by apply CWE.wrong_peer_with_permitted_access

end VulnologyTests.Proofs.EndpointRestrictionAccess
