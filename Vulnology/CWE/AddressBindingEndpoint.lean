import Vulnology.CWE.AddressBinding
import Vulnology.CWE.EndpointRestriction

namespace CWE

/-- The binding concerns the same established, protected channel. A wildcard
creates the endpoint weakness only when the effective controls actually admit
a peer outside the intended set. -/
theorem unrestricted_binding_with_unintended_peer {m : ResourceBinding R O} {r : R} {o : O}
    (channels : EndpointRestriction O C P) (c : C) (p : P)
    (established : channels.established o c) (operation : channels.protectedOperation o c)
    (peerFromBinding : m.assigns r o (.ipv4 0 0 0 0) → channels.admits o c p)
    (unintended : ¬ channels.intended o c p) (binding : BindingToUnrestrictedIPAddress m r o) :
    ImproperRestrictionOfChannelToIntendedEndpoints channels o :=
  ⟨c, established, operation, p, peerFromBinding binding.2, unintended⟩

theorem unrestricted_binding_with_verified_peer :
    ∃ (m : ResourceBinding Unit Unit) (channels : EndpointRestriction Unit Unit Bool),
      BindingToUnrestrictedIPAddress m () () ∧ channels.established () () ∧
      channels.protectedOperation () () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints channels () := by
  let m : ResourceBinding Unit Unit := ⟨fun _ => True, fun _ _ a => a = .ipv4 0 0 0 0⟩
  let channels : EndpointRestriction Unit Unit Bool := ⟨fun _ _ => True, fun _ _ => True,
    fun _ _ p => p = true, fun _ _ p => p = true⟩
  exact ⟨m, channels, ⟨trivial, rfl⟩, trivial, trivial, contained_peers_exclude_923 (fun _ _ _ _ h => h)⟩

end CWE
