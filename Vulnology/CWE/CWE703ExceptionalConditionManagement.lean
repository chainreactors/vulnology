import Vulnology.CWE.ExceptionalCondition
import Vulnology.CWE.CWE755ExceptionalConditionHandling

/-! CWE-703, Pillar. The product is not prepared to anticipate or handle an
approved unusual condition. Anticipation is independent of occurrence; actual
handling still binds the same condition, response and reference requirements. -/
namespace CWE

abbrev ImproperExceptionalConditionManagement
    (m : ExceptionalConditionManagement Site Condition Response) (site : Site) : Prop :=
  m.handling.inScope site ∧ m.handling.reached site ∧ ∃ condition,
    m.handling.unusual site condition ∧ ¬ m.Prepared site condition

theorem improperExceptionalHandling_implies_improperExceptionalManagement
    {m : ExceptionalConditionManagement Site Condition Response} {site}
    (h : ImproperExceptionalConditionHandling m.handling site) :
    ImproperExceptionalConditionManagement m site := by
  rcases h with ⟨scope, reached, condition, response, unusual, occurred, responded, wrong⟩
  exact ⟨scope, reached, condition, unusual,
    fun prepared => wrong (prepared.2 occurred response responded)⟩

theorem preparedConditions_exclude_exceptionalManagementFailure
    {m : ExceptionalConditionManagement Site Condition Response} {site}
    (prepared : ∀ condition, m.handling.unusual site condition → m.Prepared site condition) :
    ¬ ImproperExceptionalConditionManagement m site := by
  rintro ⟨_, _, condition, unusual, wrong⟩
  exact wrong (prepared condition unusual)

end CWE
