import VulnologyExamples.PointerExpressionExamples
import Vulnology.CWE.CWE682IncorrectCalculation

namespace VulnologyTests.Proofs.PointerExpressionExamples__CWE682IncorrectCalculation

theorem case_468_zero_offset_preserves_the_consumed_address_despite_wrong_units : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in
  let m := scaleModel elementScaled environment ⟨25, .advanceBytes word 0⟩
  let observed := { m.calculation with consumed := fun _ result use => result = some 0 ∧ use = .resourceManagement }
  IncorrectPointerScaling m () ∧ observed.consumed () (some 0) .resourceManagement ∧ ¬ IncorrectCalculation observed ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by
  refine ⟨zero_does_not_repair_units.1, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, result, use, _, wrong, value, _⟩
  subst result
  exact wrong ⟨⟨.advanced word 0 1, .value 0⟩, rfl, rfl⟩

theorem case_469_undefined_foreign_subtraction_produces_no_size : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in
  let returned := match run foreignDifference environment distanceRequest with
    | .executed operation => operation.outcome.value?
    | .returned value => some value
    | .error _ => none
  PointerSubtractionAcrossChunks (subtractionModel foreignDifference environment distanceRequest) () ∧
    run foreignDifference environment distanceRequest = .executed ⟨.subtracted word foreign, .undefined⟩ ∧
    ∀ (approved : Int → Prop) (used : Int → SensitiveUse → Prop), ¬ IncorrectCalculation (Calculation.fromReturn returned approved used) ()
) :=
open CWE CWE.PointerExpressionExamples in
  ⟨actual_foreign_subtraction, rfl, fun _ _ => noReturnedValue_excludes_incorrectCalculation rfl⟩

end VulnologyTests.Proofs.PointerExpressionExamples__CWE682IncorrectCalculation
