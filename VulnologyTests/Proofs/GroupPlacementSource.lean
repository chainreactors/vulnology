import Vulnology.CWE.GroupPlacementSource

namespace VulnologyTests.Proofs.GroupPlacementSource

theorem case_842_enrollment_management_iff : (
open CWE.Subscription.Groups in ∀ e : Evidence, e.management ↔ e.policy.productDuty = true ∧ e.violation
) :=
@CWE.Subscription.Groups.management_iff

end VulnologyTests.Proofs.GroupPlacementSource
