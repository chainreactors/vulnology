import VulnologyTests.Assert
import Vulnology.Mod.ArrayIndex

namespace VulnologyTests.Rejections.ArrayIndex

-- array-wrong-bounds-safe-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ¬ ImproperArrayIndexValidation (arrays checkOtherArray) ⟨0, 4, false⟩
) :=
CWE.ArrayIndexExamples.correct_for_all_inputs _

-- array-trusted-untrusted-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperArrayIndexValidation trustedInput ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.wrong_array_bounds

-- array-unrelated-influence-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperArrayIndexValidation unrelatedInfluence ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.wrong_array_bounds

-- array-other-target-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperArrayIndexValidation otherUse ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.wrong_array_bounds

-- array-ignore-gate-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ¬ ImproperBufferBounds (raw extents) ⟨0, 4, false⟩
) :=
CWE.ArrayIndexExamples.enforced_all_inputs_safe _

end VulnologyTests.Rejections.ArrayIndex
