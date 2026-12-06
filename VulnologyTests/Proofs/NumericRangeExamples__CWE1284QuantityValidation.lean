import VulnologyExamples.NumericRangeExamples
import Vulnology.CWE.CWE1284QuantityValidation

namespace VulnologyTests.Proofs.NumericRangeExamples__CWE1284QuantityValidation

theorem case_839_independent_complete_quantity_check_at_the_same_input : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in
  let quantity : ProjectedValidation Request Int :=
    ⟨(model repaired).site, Request.value, fun n => 1 ≤ n ∧ n ≤ 5⟩
  NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) below ∧ ¬ ImproperQuantityValidation quantity below
) :=
open CWE CWE.NumericRangeExamples in
  ⟨below_minimum, correctValidation_excludes_improperInputValidation ⟨false, rfl, by decide⟩⟩

end VulnologyTests.Proofs.NumericRangeExamples__CWE1284QuantityValidation
