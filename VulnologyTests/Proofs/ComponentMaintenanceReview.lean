import Vulnology.CWE.ComponentMaintenanceReview

namespace VulnologyTests.Proofs.ComponentMaintenanceReview

theorem case_1104_finite_support_roster : (
open CWE.ComponentMaintenance in ∀ r : Review, r.test = true ↔ r.meaning
) :=
CWE.ComponentMaintenance.Review.correct

theorem case_1104_absence_requires_complete_provider_activity : (
open CWE.ComponentMaintenance in ∀ {r : Review}, r.check = .ok r → r.test = true → r.delegatesComplete = true ∧ ∀ a ∈ r.owner :: r.proxies, ∃ row ∈ r.activity, row.actor = a
) :=
@CWE.ComponentMaintenance.Review.checked_absence

end VulnologyTests.Proofs.ComponentMaintenanceReview
