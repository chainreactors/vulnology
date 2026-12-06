import VulnologyTests.Assert
import Vulnology.Mod.MissingParameterPop

namespace VulnologyTests.Rejections.MissingParameterPop

-- missing-parameter-pop-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model repaired) shortCall
) :=
CWE.MissingParameterPopExamples.short_call

-- missing-parameter-pop-dynamic-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model dynamicCleanup) shortCall
) :=
CWE.MissingParameterPopExamples.short_call

-- missing-parameter-pop-exact-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model fixedCleanup) exactCall
) :=
CWE.MissingParameterPopExamples.short_call

-- missing-parameter-pop-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter unobserved shortCall
) :=
CWE.MissingParameterPopExamples.short_call

-- missing-parameter-pop-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in ¬ FailureToHandleMissingParameter (model fixedCleanup) shortCall
) :=
CWE.MissingParameterPopExamples.repaired_all_safe CWE.MissingParameterPopExamples.shortCall

-- missing-parameter-pop-reject-after-pop-safe-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in ¬ FailureToHandleMissingParameter (model rejectAfterPop) shortCall
) :=
CWE.MissingParameterPopExamples.repaired_all_safe CWE.MissingParameterPopExamples.shortCall

-- missing-parameter-pop-caller-preserved-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in (fixedCleanup shortCall).stack = [99]
) :=
by decide

-- missing-parameter-pop-no-pop-overclaim
expect_proof_error
example : (
open CWE CWE.MissingParameterPopExamples in (model fixedCleanup).Defect shortCall ⟨shortCall.arguments, 0⟩
) :=
by exact ⟨⟨0, by decide⟩, by decide, rfl⟩

end VulnologyTests.Rejections.MissingParameterPop
