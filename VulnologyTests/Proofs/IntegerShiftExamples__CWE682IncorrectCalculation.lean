import VulnologyExamples.IntegerShiftExamples
import Vulnology.CWE.CWE682IncorrectCalculation

namespace VulnologyTests.Proofs.IntegerShiftExamples__CWE682IncorrectCalculation

theorem case_1335_undefined_negative_shift_produces_no_word : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in
  let returned := match unchecked negative with
    | .executed execution => match execution.outcome with | .value word => some word | .undefined => none
    | .error _ => none
  IncorrectBitwiseShiftOfInteger (model unchecked negative) () ∧
    ∀ (approved : Int → Prop) (used : Int → SensitiveUse → Prop), ¬ IncorrectCalculation (Calculation.fromReturn returned approved used) ()
) :=
open CWE CWE.IntegerShiftExamples in
  ⟨negative_execution, fun _ _ => noReturnedValue_excludes_incorrectCalculation rfl⟩

end VulnologyTests.Proofs.IntegerShiftExamples__CWE682IncorrectCalculation
