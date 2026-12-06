import VulnologyTests.Assert
import Vulnology.CWE.NulCharacter

namespace VulnologyTests.Rejections.NulCharacter

-- nul-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in NullCharacterNeutralization (model .quoted) [7, 0, 8]
) :=
CWE.NulCharacterExamples.nul_changes

-- nul-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ¬ NullCharacterNeutralization (model .raw) [7, 0, 8]
) :=
CWE.NulCharacterExamples.quoted_all_safe [7, 0, 8]

-- nul-absent-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in NullCharacterNeutralization (model .raw) [7, 8]
) :=
CWE.NulCharacterExamples.nul_changes

-- nul-missing-trace-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in NullCharacterNeutralization missingTrace [7, 0, 8]
) :=
CWE.NulCharacterExamples.nul_changes

-- nul-first-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ¬ NullCharacterNeutralization (model .quoteFirst) [7, 0, 8]
) :=
CWE.NulCharacterExamples.quoted_all_safe [7, 0, 8]

-- nul-wrong-position-overclaim
expect_proof_error
example : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in (model .raw).NulAt [7, 0, 8] 0
) :=
by exact (by decide : ([7, 0, 8] : List Nat)[1]? = some 0)

end VulnologyTests.Rejections.NulCharacter
