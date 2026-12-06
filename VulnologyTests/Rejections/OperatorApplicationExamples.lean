import VulnologyTests.Assert
import VulnologyExamples.OperatorApplicationExamples

namespace VulnologyTests.Rejections.OperatorApplicationExamples

-- operator-assignment-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ¬ AssignmentInsteadOfComparison (model (.perform .assign) comparison state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_481 _ _ _

-- operator-comparison-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ¬ ComparisonInsteadOfAssignment (model (.perform .equal) assignment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_481 _ _ _

-- operator-inequality-safety-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ¬ IncorrectOperator (model (.perform .notEqual) comparison state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_481 _ _ _

-- operator-constant-application-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (model (.constant true) comparison state request).applied () .equal (0,1) (.boolean false)
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in by
  change (model (.constant true) comparison state request).applied () .equal (0,1) (.boolean false)
  unfold model
  decide

-- operator-missing-zero-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (run .reference (some comparison) state ⟨12, none⟩).2 = .applied ⟨.equal, 0, 0, 0, .boolean true⟩
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in by decide

-- operator-unknown-success-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (run .reference none state request).2 = .returned false
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in by decide

-- operator-comparison-writes-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (run (.perform .equal) (some assignment) state request).1.cell = 1
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in by decide

-- operator-coincident-branch-repairs-overclaim
expect_proof_error
example : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ¬ AssignmentInsteadOfComparison (model (.perform .assign) comparison { state with cell := 1 } request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_481 _ _ _

end VulnologyTests.Rejections.OperatorApplicationExamples
