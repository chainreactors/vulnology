import Vulnology.Mod.PositionedSpecialElements
import Vulnology.CWE.CWE158NulCharacter

/-! Reuse the existing parser and approved original-position traces. In this
protocol NUL splits records instead of terminating the input: both sides remain
in the interpreted result. Quoting preserves NUL as an ordinary data value. -/
namespace CWE.NulCharacterExamples

open NeutralizationExamples PositionedElementExamples

theorem nul_changes : NullCharacterNeutralization (model .raw) [7, 0, 8] := by
  apply exposes (positions := [1]) (position := 1)
  · decide
  · decide
  · intro index member
    have equal : index = 1 := by simpa using member
    subst index
    exact ⟨⟨0, rfl, rfl⟩, rfl⟩
  · decide
  · rfl
  · rfl
  · decide

theorem nul_retains_suffix : parse (raw [7, 0, 8]) = [[7], [8]] := rfl

theorem quoted_all_safe (input) : ¬ NullCharacterNeutralization (model .quoted) input :=
  quoted_all_locations_safe input _ 1

theorem nul_can_be_literal : 0 ∈ (model .quoted).source [7, 0, 8] ∧
    ¬ NullCharacterNeutralization (model .quoted) [7, 0, 8] :=
  ⟨by decide, quoted_all_safe _⟩

theorem absent_nul_safe : ¬ NullCharacterNeutralization (model .raw) [7, 8] :=
  sourceWithoutNul_excludes_nullCharacterNeutralization (by decide)

theorem empty_source_safe : ¬ NullCharacterNeutralization (model .raw) [] :=
  sourceWithoutNul_excludes_nullCharacterNeutralization (by decide)

theorem missing_trace_safe (input) : ¬ NullCharacterNeutralization missingTrace input :=
  missing_trace_cannot_claim_location input _ 1

theorem nul_after_first_still_changes : NullCharacterNeutralization (model .quoteFirst) [7, 0, 8] := by
  apply exposes (positions := [1]) (position := 1)
  · decide
  · decide
  · intro index member
    have equal : index = 1 := by simpa using member
    subst index
    exact ⟨⟨0, rfl, rfl⟩, rfl⟩
  · decide
  · rfl
  · rfl
  · decide

end CWE.NulCharacterExamples
