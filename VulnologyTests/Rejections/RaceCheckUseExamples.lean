import VulnologyTests.Assert
import VulnologyExamples.RaceCheckUseExamples

namespace VulnologyTests.Rejections.RaceCheckUseExamples

-- race-rechecked-borrows-toctou
expect_proof_error
example : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in TimeOfCheckUseRace (interpretation .rechecked) initial
) :=
by exact CWE.CheckUseExamples.target_replacement_is_toctou

-- race-missing-check-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .unchecked [.use .primary, pathCheck] initial).error = none
) :=
by rfl

-- race-unrelated-ticket-is-accepted-overclaim
expect_proof_error
example : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .unchecked [pathCheck, .use .secondary] initial).error = none
) :=
by rfl

end VulnologyTests.Rejections.RaceCheckUseExamples
