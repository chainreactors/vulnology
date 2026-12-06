import Vulnology.Theories.GoInterfaceAssertion

namespace VulnologyTests.Proofs.GoInterfaceAssertion

theorem go_interface_all_methods : (
open _root_.GoInterfaceAssertion in ∀ {r : Report} {source revision methods}, r.read source revision = .ok methods → (r.implements = true ↔ methods.length = r.methods.length)
) :=
@GoInterfaceAssertion.Report.accepted_membership

end VulnologyTests.Proofs.GoInterfaceAssertion
