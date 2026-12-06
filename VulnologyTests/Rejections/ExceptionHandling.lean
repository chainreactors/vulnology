import VulnologyTests.Assert
import Vulnology.Mod.ExceptionHandling

namespace VulnologyTests.Rejections.ExceptionHandling

-- exception-uncaught-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ExceptionExamples in ¬ UncaughtException (exceptions uncaught) (some .denied)
) :=
CWE.ExceptionExamples.thrown_uncaught

-- exception-swallowed-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ExceptionExamples in ¬ DetectedErrorWithoutAction (detection swallowed) (some .denied)
) :=
CWE.ExceptionExamples.swallowed_has_no_action

-- exception-wrong-response-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ExceptionExamples in ¬ ImproperExceptionalConditionHandling (handling wrongResponse) (some .denied)
) :=
CWE.ExceptionExamples.wrong_action_is_improper_handling

-- exception-no-throw-overclaim
expect_proof_error
example : (
open CWE CWE.ExceptionExamples in UncaughtException (exceptions uncaught) none
) :=
CWE.ExceptionExamples.no_throw_no_catch_defect CWE.ExceptionExamples.uncaught

end VulnologyTests.Rejections.ExceptionHandling
