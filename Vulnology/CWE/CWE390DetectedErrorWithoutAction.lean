import Vulnology.CWE.ExceptionalCondition
import Vulnology.CWE.CWE703ExceptionalConditionManagement

/-! CWE-390, Base. A specific actual error is detected, but there is explicitly
no response when the approved error contract requires action. No observation
cannot be substituted for the `none` response witness. An intentional permitted
no-op is distinct. A logging/handling action is not classified as absent. -/
namespace CWE

abbrev DetectedErrorWithoutAction
    (m : DetectedErrorHandling Site Condition Response) (site : Site) : Prop :=
  m.handling.inScope site ∧ m.handling.reached site ∧ ∃ condition,
    m.handling.holds site condition ∧ m.isError site condition ∧ m.detected site condition ∧
      m.handling.responded site condition none ∧ ¬ m.handling.intended site condition none

theorem detectedErrorWithoutAction_implies_exceptionalHandlingFailure
    {m : DetectedErrorHandling Site Condition Response} {site}
    (h : DetectedErrorWithoutAction m site)
    (unusual : ∀ condition, m.handling.holds site condition → m.isError site condition →
      m.handling.unusual site condition) : ImproperExceptionalConditionHandling m.handling site := by
  rcases h with ⟨scope, reached, condition, occurred, error, _, absent, wrong⟩
  exact ⟨scope, reached, condition, none, unusual condition occurred error, occurred, absent, wrong⟩

end CWE
