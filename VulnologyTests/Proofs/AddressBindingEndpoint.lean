import Vulnology.CWE.AddressBindingEndpoint

namespace VulnologyTests.Proofs.AddressBindingEndpoint

theorem case_1327_established_unintended_peer : (
open CWE in ∀ {R O C P : Type} {m : ResourceBinding R O} {r : R} {o : O} (channels : EndpointRestriction O C P) (c : C) (p : P), channels.established o c → channels.protectedOperation o c → (m.assigns r o (.ipv4 0 0 0 0) → channels.admits o c p) → ¬ channels.intended o c p → BindingToUnrestrictedIPAddress m r o → ImproperRestrictionOfChannelToIntendedEndpoints channels o
) :=
by apply CWE.unrestricted_binding_with_unintended_peer

theorem case_1327_restricted_peer_on_wildcard : (
open CWE in ∃ (m : ResourceBinding Unit Unit) (channels : EndpointRestriction Unit Unit Bool), BindingToUnrestrictedIPAddress m () () ∧ channels.established () () ∧ channels.protectedOperation () () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints channels ()
) :=
by apply CWE.unrestricted_binding_with_verified_peer

end VulnologyTests.Proofs.AddressBindingEndpoint
