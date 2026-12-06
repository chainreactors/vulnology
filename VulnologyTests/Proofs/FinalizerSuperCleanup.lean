import Vulnology.CWE.FinalizerSuperCleanup

namespace VulnologyTests.Proofs.FinalizerSuperCleanup

theorem case_568_to_459 : (
open CWE in ∀ {S R T : Type} {d : FinalizerDelegation S}, FinalizerWithoutSuperFinalize d → ∀ (m : SupportingResourceCleanup R T) (r : R) (t : T), m.inScope r t → m.temporaryOrSupporting r → (∃ u, m.before u t ∧ m.used r u) → m.cleanupDue r t → m.remains r t → (∃ b, m.completedAsRequired r t = some b) → (m.completedAsRequired r t = some true → d.parentCalls ≠ []) → IncompleteCleanup m r t
) :=
fun h => CWE.FinalizerDelegation.incomplete_cleanup h

theorem case_568_cleanup_by_another_route : (
open CWE in ∃ (d : FinalizerDelegation Nat) (m : SupportingResourceCleanup Unit Nat), FinalizerWithoutSuperFinalize d ∧ m.used () 0 ∧ m.cleanupDue () 1 ∧ ¬ IncompleteCleanup m () 1
) :=
CWE.FinalizerDelegation.cleanup_without_delegation

end VulnologyTests.Proofs.FinalizerSuperCleanup
