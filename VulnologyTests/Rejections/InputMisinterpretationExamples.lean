import VulnologyTests.Assert
import VulnologyExamples.InputMisinterpretationExamples

namespace VulnologyTests.Rejections.InputMisinterpretationExamples

-- 115-reject-difference-without-independent-error
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in MisinterpretationOfInput (model (leftReceipt conflicting) firstSpecification) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in by rw [misinterpretation_iff]; decide

-- 115-reject-containment-erases-misinterpretation
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput (model (leftReceipt conflicting) lastSpecification) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in by rw [misinterpretation_iff]; decide

-- 115-reject-multiple-accepted-meanings-as-error
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in MisinterpretationOfInput multipleMeanings ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in by exact independent_specification_identifies_wrong_meaning

-- 115-reject-unknown-policy-as-safe
expect_proof_error
example : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in CWE.ParserInputAssessment.assess none (evaluate .unchecked environment (some conflicting) machine request).2 = .ok false
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in by rfl

end VulnologyTests.Rejections.InputMisinterpretationExamples
