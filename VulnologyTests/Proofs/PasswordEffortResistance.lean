import Vulnology.CWE.PasswordEffortResistance

namespace VulnologyTests.Proofs.PasswordEffortResistance

theorem case_916_feasible_preimage_recovery : (
open CWE in ∀ {U S W R : Type} (m : PasswordHashWork U S W) (h : HashSecurity U S R) (u : U) (s : S), PasswordHashWithInsufficientEffort m u s → (m.generated u s → h.used u s) → h.expected u .preimage → (∀ c, m.offlineTest u s c → m.affordable u c → ∃ r, h.withinBudget u r ∧ h.reachesChance u s .preimage r) → UseOfWeakHash h u s
) :=
@CWE.PasswordHashWork.preimage_under_budget

theorem case_916_cheap_check_without_recovery : (
open CWE in ∃ (m : PasswordHashWork Unit Unit Unit) (h : HashSecurity Unit Unit Unit), PasswordHashWithInsufficientEffort m () () ∧ h.used () () ∧ h.expected () .preimage ∧ ¬ UseOfWeakHash h () ()
) :=
CWE.PasswordHashWork.cheap_test_without_recovery

end VulnologyTests.Proofs.PasswordEffortResistance
