import Vulnology.CWE.NumericRangeModel
import Vulnology.CWE.CWE1284QuantityValidation

namespace VulnologyTests.Proofs.NumericRangeModel__CWE1284QuantityValidation

theorem case_839_to_1284_lower_verdict_for_the_specified_quantity : (
open CWE in ∀ {Input : Type} (m : NumericRangeValidation Input) (quantity : ProjectedValidation Input Int) input,
  quantity.site = m.lowerValidation.site → quantity.extract input = m.value input →
  (quantity.valid (m.value input) ↔ (m.range input).lower ≤ m.value input) →
  NumericRangeComparisonWithoutMinimumCheck m input → ImproperQuantityValidation quantity input
) :=
by
  intro I m quantity input site value policy defect
  refine ⟨?_, fun good => defect.2.2 ?_⟩
  · change quantity.site.inScope input ∧ quantity.site.received input ∧ quantity.site.mustValidate input
    rw [site]
    exact defect.1
  · obtain ⟨verdict, checked, agrees⟩ := good
    change quantity.site.check input = some verdict at checked
    rw [site] at checked
    refine ⟨verdict, checked, fun accepted => policy.mp ?_⟩
    rw [← value]
    exact agrees.mp accepted

end VulnologyTests.Proofs.NumericRangeModel__CWE1284QuantityValidation
