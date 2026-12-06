import Vulnology.CWE.Decision
import Vulnology.CWE.ExceptionalCondition
import Vulnology.CWE.ExceptionalCheck

/-! CWE-754, Class. A required check for an unusual/exceptional condition is
missing or disagrees with the independent condition at a reached site. No
successful exploit, thrown language exception or return-value mechanism is
required. A correct check can still be followed by incorrect handling. -/
namespace CWE

abbrev ImproperExceptionalConditionCheck
    (m : ExceptionalConditionCheck Site Condition) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ ∃ condition,
    m.unusual site condition ∧ m.required site condition ∧
      ¬ Decision.Correct (m.holds site condition) (m.check site condition)

theorem correctChecks_exclude_exceptionalCheckFailure
    {m : ExceptionalConditionCheck Site Condition} {site}
    (correct : ∀ condition, m.unusual site condition → m.required site condition →
      Decision.Correct (m.holds site condition) (m.check site condition)) :
    ¬ ImproperExceptionalConditionCheck m site := by
  rintro ⟨_, _, condition, unusual, required, wrong⟩
  exact wrong (correct condition unusual required)

end CWE
