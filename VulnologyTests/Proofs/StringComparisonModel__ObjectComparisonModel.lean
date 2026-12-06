import Vulnology.CWE.StringComparisonModel
import Vulnology.CWE.ObjectComparisonModel

namespace VulnologyTests.Proofs.StringComparisonModel__ObjectComparisonModel

theorem case_597_to_595_missed_contents : (
open CWE in ∀ {S E Op R : Type} (strings : StringComparison S E Op R) (objects : ObjectComparison S E Op R) (s : S),
  objects.operation = strings.operation → objects.contentsRequired s →
  objects.equivalentContents s (objects.operation.comparison.left s) (objects.operation.comparison.right s) →
  (∀ op result, strings.operation.Applied s op result → ¬ strings.approvedOperator s op →
    objects.referenceOperator s op ∧ ¬ objects.detectsEquivalent s result) →
  WrongOperatorInStringComparison strings s → ComparisonOfReferencesInsteadOfContents objects s
) :=
open CWE in fun strings objects s same required equivalent missed ⟨_, op, result, actual, wrong⟩ =>
  ⟨required, equivalent, op, result, by rw [same]; exact actual, missed op result actual wrong⟩

end VulnologyTests.Proofs.StringComparisonModel__ObjectComparisonModel
