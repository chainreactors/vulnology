import VulnologyTests.Assert
import VulnologyExamples.ParserDifferentialExamples

namespace VulnologyTests.Rejections.ParserDifferentialExamples

-- 1471-containment-erases-difference-overclaim
expect_proof_error
example : (
¬ CWE.InsufficientlyControlledParserDifferential (CWE.ParserDifferentialInterpretation.model (CWE.ParserDifferentialExamples.known CWE.ParserDifferentialExamples.conflicting) (CWE.ParserDifferentialExamples.observation CWE.ParserDifferentialExamples.conflicting false false (some .securityDisagreement))) ()
) :=
(CWE.ParserDifferentialExamples.checked_contains_dispatch_without_erasing_difference).2

-- 1471-ordinary-output-difference-is-security-overclaim
expect_proof_error
example : (
CWE.InsufficientlyControlledParserDifferential (CWE.ParserDifferentialInterpretation.model (CWE.ParserDifferentialExamples.known CWE.ParserDifferentialExamples.normal) (CWE.ParserDifferentialExamples.observation CWE.ParserDifferentialExamples.normal true true none)) ()
) :=
(CWE.ParserDifferentialExamples.ordinary_order_difference_is_not_security_difference).2

-- 1471-unknown-input-is-empty-overclaim
expect_proof_error
example : (
CWE.ParserDifferentialRuntime.evaluate .checked CWE.ParserDifferentialExamples.environment none CWE.ParserDifferentialExamples.machine CWE.ParserDifferentialExamples.request = CWE.ParserDifferentialRuntime.evaluate .checked CWE.ParserDifferentialExamples.environment (some []) CWE.ParserDifferentialExamples.machine CWE.ParserDifferentialExamples.request
) :=
by decide

-- 1471-deny-all-preserves-availability-overclaim
expect_proof_error
example : (
(CWE.ParserDifferentialRuntime.evaluate .abortBefore CWE.ParserDifferentialExamples.environment (some CWE.ParserDifferentialExamples.normal) CWE.ParserDifferentialExamples.machine CWE.ParserDifferentialExamples.request).1.dispatches = (CWE.ParserDifferentialRuntime.evaluate .checked CWE.ParserDifferentialExamples.environment (some CWE.ParserDifferentialExamples.normal) CWE.ParserDifferentialExamples.machine CWE.ParserDifferentialExamples.request).1.dispatches
) :=
by decide

-- 1471-downstream-failure-erases-effects-overclaim
expect_proof_error
example : (
(CWE.ParserDifferentialRuntime.evaluate .abortAfter CWE.ParserDifferentialExamples.environment (some CWE.ParserDifferentialExamples.conflicting) CWE.ParserDifferentialExamples.machine CWE.ParserDifferentialExamples.request).1 = CWE.ParserDifferentialExamples.machine
) :=
by decide

end VulnologyTests.Rejections.ParserDifferentialExamples
