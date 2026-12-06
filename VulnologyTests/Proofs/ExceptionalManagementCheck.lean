import Vulnology.CWE.ExceptionalManagementCheck

namespace VulnologyTests.Proofs.ExceptionalManagementCheck

theorem case_754_to_703_refinement : (
open CWE in ∀ {Site : Type} {Condition : Type}
  {Response : Type} {checks : ExceptionalConditionCheck Site Condition}
  {management : ExceptionalConditionManagement Site Condition Response} {site : Site},
  management.handling.toExceptionalConditions = checks.toExceptionalConditions →
    (∀ (condition : Condition),
        management.anticipated site condition →
          checks.required site condition →
            Decision.Correct (checks.holds site condition) (checks.check site condition)) →
      ImproperExceptionalConditionCheck checks site → ImproperExceptionalConditionManagement management site
) :=
@CWE.improperExceptionalCheck_implies_improperExceptionalManagement

end VulnologyTests.Proofs.ExceptionalManagementCheck
