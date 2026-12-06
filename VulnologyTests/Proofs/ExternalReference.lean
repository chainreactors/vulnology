import Vulnology.CWE.ExternalReference

namespace VulnologyTests.Proofs.ExternalReference

theorem case_610_all_used_targets_permitted : (
open CWE in ∀ (m : ControlledReference Unit Unit Unit), (∀ n r, m.reference.uses () n r → m.reference.intended () r) → ¬ ExternallyControlledReferenceToAnotherSphere m ()
) :=
by intro m within; exact m.contained () within

end VulnologyTests.Proofs.ExternalReference
