import Vulnology.CWE.FinalizerDelegation
import Vulnology.CWE.IncompleteCleanupModel

namespace CWE.FinalizerDelegation

/-- The host ties this finalizer to the observed cleanup boundary. If cleanup
could complete by another route, the delegation premise does not hold. -/
theorem incomplete_cleanup {S R T : Type} {d : FinalizerDelegation S} (bad : FinalizerWithoutSuperFinalize d)
    (m : SupportingResourceCleanup R T) (r : R) (t : T)
    (scope : m.inScope r t) (resource : m.temporaryOrSupporting r)
    (used : ∃ u, m.before u t ∧ m.used r u) (due : m.cleanupDue r t)
    (remaining : m.remains r t) (measured : ∃ result, m.completedAsRequired r t = some result)
    (delegation : m.completedAsRequired r t = some true → d.parentCalls ≠ []) : IncompleteCleanup m r t := by
  obtain ⟨result, actual⟩ := measured
  refine ⟨scope, resource, used, due, remaining, ?_⟩
  cases result with
  | false => exact actual
  | true => exact False.elim (delegation actual bad.2)

theorem alternate_cleanup {S R T : Type} {d : FinalizerDelegation S}
    (bad : FinalizerWithoutSuperFinalize d) (m : SupportingResourceCleanup R T) (r : R) (t : T)
    (done : m.completedAsRequired r t = some true) :
    FinalizerWithoutSuperFinalize d ∧ ¬ IncompleteCleanup m r t :=
  ⟨bad, completed_cleanup_excludes_459 done⟩

theorem cleanup_without_delegation :
    ∃ (d : FinalizerDelegation Nat) (m : SupportingResourceCleanup Unit Nat),
      FinalizerWithoutSuperFinalize d ∧ m.used () 0 ∧ m.cleanupDue () 1 ∧ ¬ IncompleteCleanup m () 1 := by
  let m : SupportingResourceCleanup Unit Nat :=
    ⟨⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩, fun _ _ => True, fun _ => True,
      fun _ t => t = 0, fun _ t => t = 1, fun _ _ => False, fun _ _ => some true⟩
  exact ⟨⟨true, []⟩, m, ⟨rfl, rfl⟩, rfl, rfl, completed_cleanup_excludes_459 (by rfl)⟩

end CWE.FinalizerDelegation
