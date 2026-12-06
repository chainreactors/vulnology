import Vulnology.CWE.EndpointRestriction

namespace VulnologyTests.Proofs.EndpointRestriction

theorem case_923_established_intended_set : (
open CWE in ∀ {O C P : Type} {m : EndpointRestriction O C P} {o : O}, (∀ c, m.established o c → m.protectedOperation o c → ∀ p, m.admits o c p → m.intended o c p) → ¬ ImproperRestrictionOfChannelToIntendedEndpoints m o
) :=
by apply CWE.contained_peers_exclude_923

theorem case_923_one_intended_peer : (
open CWE in ∃ m : EndpointRestriction Unit Unit Bool, m.admits () () true ∧ m.intended () () true ∧ ImproperRestrictionOfChannelToIntendedEndpoints m ()
) :=
by apply CWE.expected_peer_does_not_establish_restriction

end VulnologyTests.Proofs.EndpointRestriction
