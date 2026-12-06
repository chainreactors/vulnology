import VulnologyExamples.CalculationExamples
import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow
import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE193OffByOne
import Vulnology.CWE.RangeQuantityValidation

namespace CWE.QuantityCalculation

open IntegerEvaluation NumericRangeProtocol CalculationExamples

/-- Derive the product in the declared unit before interpreting the machine result. -/
theorem product_overflow (range : IntegerRange) (count unitCost : Int)
    (large : range.upper < count * unitCost) :
    IntegerOverflow (exactWrap range false) (count * unitCost) := by
  let value := count * unitCost
  refine ⟨trivial, large, some (range.wrap value), rfl, ?_⟩
  intro correct
  have eq : range.wrap value = value := Option.some.inj correct
  have bound := (range.wrap_in_range value).2
  rw [eq] at bound
  exact Int.lt_irrefl _ (Int.lt_of_lt_of_le large bound)

/-- Re-expressing an input in another unit preserves the verdict when
the supplied conversion preserves the independently prescribed property. -/
theorem reexpress {I U V : Type} (p : ProjectedValidation I U) (convert : U → V)
    (valid : V → Prop) (agrees : ∀ x, valid (convert x) ↔ p.valid x) (i : I) :
    ImproperQuantityValidation (⟨p.site, convert ∘ p.extract, valid⟩ : ProjectedValidation I V) i ↔
      ImproperQuantityValidation p i := by
  change (_ ∧ ¬ Decision.Correct (valid (convert (p.extract i))) _) ↔
    (_ ∧ ¬ Decision.Correct (p.valid (p.extract i)) _)
  rw [propext (agrees (p.extract i))]

private def counts : IntegerRange := ⟨1, 4, by decide⟩

theorem accepted_count_overflows_total :
    ¬ ImproperQuantityValidation (quantity counts repaired) 2 ∧
    IntegerOverflow (exactWrap unsignedByte false) (2 * 128) :=
  ⟨repaired_quantity counts 2, product_overflow unsignedByte 2 128 (by decide)⟩

theorem invalid_count_with_representable_total :
    ImproperQuantityValidation (quantity counts maximumOnly) 0 ∧
    ¬ IntegerOverflow (exactWrap unsignedByte false) (0 * 128) :=
  ⟨(maximum_only_quantity ..).mpr (by decide), fun bad => (by decide : ¬ unsignedByte.upper < 0 * 128) bad.2.1⟩

end CWE.QuantityCalculation
