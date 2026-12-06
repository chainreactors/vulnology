import Vulnology.CWE.StringComparisonModel
import Vulnology.CWE.OperatorApplicationModel

namespace VulnologyTests.Proofs.StringComparisonModel__OperatorApplicationModel

theorem case_597_to_480_approved_operator_changes_logic : (
open CWE in ∀ {S E Op R : Type} (strings : StringComparison S E Op R) (logic : OperatorLogic S Op (E × E) R) (s : S),
  let pair := (strings.operation.comparison.left s, strings.operation.comparison.right s)
  logic.inScope s → logic.accidental s → logic.securityRelevant s →
  (∀ op result, strings.operation.Applied s op result → logic.applied s op pair result) →
  (∃ wanted, logic.intended s pair wanted ∧ strings.approvedOperator s wanted) →
  (∀ op wanted result, logic.applied s op pair result → logic.intended s pair wanted → op ≠ wanted →
    logic.changesLogic s pair op wanted) →
  WrongOperatorInStringComparison strings s → IncorrectOperator logic s
) :=
open CWE in fun strings logic s scope accidental relevant bind ⟨wanted, intended, approved⟩ changes
    ⟨_, op, result, applied, wrong⟩ => by
  have different : op ≠ wanted := fun equal => wrong (equal ▸ approved)
  exact OperatorLogic.of_substitution (m := logic) scope accidental relevant (bind op result applied) intended different
    (changes op wanted result (bind op result applied) intended different)

end VulnologyTests.Proofs.StringComparisonModel__OperatorApplicationModel
