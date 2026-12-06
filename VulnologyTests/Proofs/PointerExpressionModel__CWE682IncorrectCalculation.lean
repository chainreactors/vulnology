import Vulnology.CWE.PointerExpressionModel
import Vulnology.CWE.CWE682IncorrectCalculation

namespace VulnologyTests.Proofs.PointerExpressionModel__CWE682IncorrectCalculation

theorem case_468_to_682_nonzero_byte_offset_used_by_a_sensitive_operation : (
open CWE in ∀ {O P : Type} (m : PointerScaling O P) (base : P → Int) o,
  (∀ p amount stride result, m.scaled o p amount stride result →
    amount ≠ 0 ∧ result = some (base p + amount * (stride : Int)) ∧ ∃ use, m.calculation.consumed o result use) →
  (∀ p amount stride result, m.scaled o p amount stride result → m.calculation.correct o result →
    result = some (base p + amount * (m.intendedStride o p amount : Int))) →
  IncorrectPointerScaling m o → IncorrectCalculation m.calculation o
) :=
by
  intro O P m base o observed approved
  rintro ⟨scope, p, amount, stride, result, scaled, wrong⟩
  obtain ⟨nonzero, computed, use, consumed⟩ := observed p amount stride result scaled
  refine ⟨scope, result, use, m.scaledProduced o p amount stride result scaled, ?_, consumed⟩
  intro correct
  have offsets := Option.some.inj (computed.symm.trans (approved p amount stride result scaled correct))
  exact wrong (Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left nonzero (Int.add_left_cancel offsets)))

theorem case_469_to_682_size_consumed_from_foreign_allocation_operands : (
open CWE in ∀ {O P L : Type} (m : PointerSubtraction O P L) o
    (returned : O → P → P → Option Int) (approved : O → P → P → Int → Prop)
    (used : O → P → P → Int → SensitiveUse → Prop),
  (∀ l r, m.subtracts o l r → m.determinesSize o l r → ∃ value use, returned o l r = some value ∧ used o l r value use) →
  (∀ l r value, m.determinesSize o l r → approved o l r value → m.allocation l = m.allocation r) →
  PointerSubtractionAcrossChunks m o → ∃ l r, m.subtracts o l r ∧ m.determinesSize o l r ∧
    IncorrectCalculation (Calculation.fromReturn (returned o l r) (approved o l r) (used o l r)) ()
) :=
by
  intro O P L m o returned approved used consumption same
  rintro ⟨_, l, r, actual, size, different⟩
  obtain ⟨value, use, outcome, consumed⟩ := consumption l r actual size
  exact ⟨l, r, actual, size, trivial, value, use, outcome, fun ok => different (same l r value size ok), consumed⟩

end VulnologyTests.Proofs.PointerExpressionModel__CWE682IncorrectCalculation
