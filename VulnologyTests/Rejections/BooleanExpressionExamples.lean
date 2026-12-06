import VulnologyTests.Assert
import VulnologyExamples.BooleanExpressionExamples

namespace VulnologyTests.Rejections.BooleanExpressionExamples

-- boolean-expression-single-true-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in tautology_is_571

-- boolean-expression-single-false-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in contradiction_is_570

-- boolean-expression-empty-domain-true-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model emptyDomain tautology) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in tautology_is_571

-- boolean-expression-empty-domain-false-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model emptyDomain contradiction) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in contradiction_is_570

-- boolean-expression-constant-return-true-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model approved (.constant true)) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in tautology_is_571

-- boolean-expression-missing-source-false-overclaim
expect_proof_error
example : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model approved (.expression none)) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in contradiction_is_570

end VulnologyTests.Rejections.BooleanExpressionExamples
