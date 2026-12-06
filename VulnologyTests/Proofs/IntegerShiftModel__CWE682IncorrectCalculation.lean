import Vulnology.CWE.IntegerShiftModel
import Vulnology.CWE.CWE682IncorrectCalculation

namespace VulnologyTests.Proofs.IntegerShiftModel__CWE682IncorrectCalculation

theorem case_1335_to_682_consumption_of_a_result_from_an_invalid_shift : (
open CWE in ∀ {O W V : Type} (m : IntegerShift O W) o
    (returned : O → W → BitwiseShiftDirection → Int → Option V)
    (approved : W → BitwiseShiftDirection → Int → V → Prop)
    (used : O → W → BitwiseShiftDirection → Int → V → SensitiveUse → Prop),
  (∀ w d n, m.executed o w d n → ∃ v u, returned o w d n = some v ∧ used o w d n v u) →
  (∀ w d n v, approved w d n v → m.ValidCount w n) →
  IncorrectBitwiseShiftOfInteger m o → ∃ w d n, m.executed o w d n ∧
    IncorrectCalculation (Calculation.fromReturn (returned o w d n) (approved w d n) (used o w d n)) ()
) :=
by
  intro O W V m o returned approved used observed valid
  rintro ⟨_, w, d, n, executed, invalid⟩
  obtain ⟨v, u, outcome, consumed⟩ := observed w d n executed
  refine ⟨w, d, n, executed, trivial, v, u, outcome, ?_, consumed⟩
  intro ok
  obtain ⟨lower, upper⟩ := valid w d n v ok
  rcases invalid with negative | tooLarge <;> omega

end VulnologyTests.Proofs.IntegerShiftModel__CWE682IncorrectCalculation
