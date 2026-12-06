import Vulnology.Mod.ExceptionalCheck
import Vulnology.Mod.ExceptionalHandling

/-! A required exceptional check can establish an anticipation defect only
when the same condition context is bound to management, and proper anticipation
requires correctness of that check. This is not inferred from ChildOf edges. -/
namespace CWE

theorem improperExceptionalCheck_implies_improperExceptionalManagement
    {checks : ExceptionalConditionCheck Site Condition}
    {management : ExceptionalConditionManagement Site Condition Response} {site}
    (same : management.handling.toExceptionalConditions = checks.toExceptionalConditions)
    (anticipatedChecks : ∀ condition, management.anticipated site condition →
      checks.required site condition → Decision.Correct (checks.holds site condition) (checks.check site condition))
    (h : ImproperExceptionalConditionCheck checks site) :
    ImproperExceptionalConditionManagement management site := by
  rcases h with ⟨scope, reached, condition, unusual, required, wrong⟩
  refine ⟨?_, ?_, condition, ?_, ?_⟩
  · change management.handling.toExceptionalConditions.inScope site
    rw [same]
    exact scope
  · change management.handling.toExceptionalConditions.reached site
    rw [same]
    exact reached
  · change management.handling.toExceptionalConditions.unusual site condition
    rw [same]
    exact unusual
  · intro prepared
    exact wrong (anticipatedChecks condition prepared.1 required)

end CWE
