import VulnologyExamples.CompressedInputExamples

namespace VulnologyTests.Proofs.CompressedInputExamples

theorem case_409_two_strict_thresholds : (
open CWE in ∀ s multiple ceiling, ImproperHandlingOfHighlyCompressedData (CompressedInputExamples.intake s) (.whole multiple ceiling) ↔ 0 < s.encoded ∧ multiple * s.encoded < s.decoded ∧ ceiling < s.decoded
) :=
CWE.CompressedInputExamples.thresholds

theorem case_409_small_or_low_ratio : (
open CWE in ¬ ImproperHandlingOfHighlyCompressedData (CompressedInputExamples.intake ⟨2,8⟩) (.whole 3 8) ∧ ¬ ImproperHandlingOfHighlyCompressedData (CompressedInputExamples.intake ⟨4,12⟩) (.whole 3 8)
) :=
CWE.CompressedInputExamples.independent_limits

theorem case_409_silent_with_zero_output : (
open CWE in ImproperHandlingOfHighlyCompressedData (CompressedInputExamples.intake ⟨2,12⟩) (.whole 3 8) ∧ ¬ AsymmetricResourceConsumption (ResourceExchange.metered ((),CompressedInputExamples.Disposition.silent) ⟨(),.produced,0⟩ 0 0 True False)
) :=
CWE.CompressedInputExamples.silent_with_zero_output

end VulnologyTests.Proofs.CompressedInputExamples
