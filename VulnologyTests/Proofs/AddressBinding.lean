import Vulnology.CWE.AddressBinding

namespace VulnologyTests.Proofs.AddressBinding

theorem case_1327_specific_assignment : (
open CWE in ∀ {R O : Type} {m : ResourceBinding R O} {r : R} {o : O} {addr : NetworkAddress}, (∀ a, m.assigns r o a → a = addr) → addr ≠ .ipv4 0 0 0 0 → ¬ BindingToUnrestrictedIPAddress m r o
) :=
by apply CWE.specific_binding_excludes_1327

end VulnologyTests.Proofs.AddressBinding
