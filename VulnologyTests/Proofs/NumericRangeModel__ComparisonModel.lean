import Vulnology.CWE.NumericRangeModel
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.NumericRangeModel__ComparisonModel

theorem case_839_to_1023_unexamined_lower_factor_at_upper_comparison : (
open CWE in ∀ {Input Factor : Type} (m : NumericRangeValidation Input)
    (factors : FactorComparison Input Int Bool Factor) (input : Input) (lower upper : Factor),
  lower ≠ upper → factors.required input lower → factors.required input upper →
  factors.comparison.left input = m.value input → factors.comparison.right input = (m.range input).upper →
  (m.upperCheck input = some true → factors.comparison.inScope input ∧ factors.comparison.reached input ∧
    factors.comparison.result input = some true) →
  (factors.examined input lower → m.MinimumVerified input) →
  NumericRangeComparisonWithoutMinimumCheck m input → ComparisonWithMissingFactors factors input
) :=
fun m factors input lower upper distinct lowerNeeded upperNeeded _ _ observed sound defect =>
  ⟨⟨true, observed defect.2.1.2⟩, ⟨lower, upper, distinct, lowerNeeded, upperNeeded⟩,
   lower, lowerNeeded, fun examined => defect.2.2 (sound examined)⟩

end VulnologyTests.Proofs.NumericRangeModel__ComparisonModel
