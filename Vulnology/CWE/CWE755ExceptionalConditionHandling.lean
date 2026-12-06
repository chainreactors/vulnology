import Vulnology.CWE.ExceptionalCondition
import Vulnology.CWE.ExceptionalHandling

/-! CWE-755, Class. An actual exceptional condition receives no handling or
incorrect handling under an independent response contract. Detection alone and
the mere availability of a handler do not establish correct actual handling. -/
namespace CWE

abbrev ImproperExceptionalConditionHandling
    (m : ExceptionalConditionHandling Site Condition Response) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ ∃ condition response,
    m.unusual site condition ∧ m.holds site condition ∧ m.responded site condition response ∧
      ¬ m.intended site condition response

theorem correctResponses_exclude_exceptionalHandlingFailure
    {m : ExceptionalConditionHandling Site Condition Response} {site}
    (correct : ∀ condition response, m.holds site condition → m.responded site condition response →
      m.intended site condition response) : ¬ ImproperExceptionalConditionHandling m site := by
  rintro ⟨_, _, condition, response, _, occurred, responded, wrong⟩
  exact wrong (correct condition response occurred responded)

end CWE
