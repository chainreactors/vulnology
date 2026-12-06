import Vulnology.CWE.QuantityCalculation

namespace VulnologyTests.Proofs.QuantityCalculation

theorem quantity_unit_equivalence : (
open CWE CWE.NumericRangeProtocol CWE.IntegerEvaluation CWE.CalculationExamples in ∀ {I U V : Type} (p : ProjectedValidation I U) (convert : U → V) (valid : V → Prop), (∀ x, valid (convert x) ↔ p.valid x) → ∀ i, ImproperQuantityValidation (⟨p.site, convert ∘ p.extract, valid⟩ : ProjectedValidation I V) i ↔ ImproperQuantityValidation p i
) :=
@CWE.QuantityCalculation.reexpress

theorem amount_product_wide : (
open CWE CWE.NumericRangeProtocol CWE.IntegerEvaluation CWE.CalculationExamples in ∀ (range : IntegerRange) (count unitCost : Int), range.upper < count * unitCost → IntegerOverflow (exactWrap range false) (count * unitCost)
) :=
CWE.QuantityCalculation.product_overflow

theorem valid_count_overflowing_total : (
open CWE CWE.NumericRangeProtocol CWE.IntegerEvaluation CWE.CalculationExamples in ¬ ImproperQuantityValidation (quantity (⟨1, 4, by decide⟩ : IntegerRange) repaired) 2 ∧ IntegerOverflow (exactWrap unsignedByte false) (2 * 128)
) :=
CWE.QuantityCalculation.accepted_count_overflows_total

theorem invalid_count_representable_total : (
open CWE CWE.NumericRangeProtocol CWE.IntegerEvaluation CWE.CalculationExamples in ImproperQuantityValidation (quantity (⟨1, 4, by decide⟩ : IntegerRange) maximumOnly) 0 ∧ ¬ IntegerOverflow (exactWrap unsignedByte false) (0 * 128)
) :=
CWE.QuantityCalculation.invalid_count_with_representable_total

end VulnologyTests.Proofs.QuantityCalculation
