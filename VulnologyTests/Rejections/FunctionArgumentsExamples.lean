import VulnologyTests.Assert
import VulnologyExamples.FunctionArgumentsExamples

namespace VulnologyTests.Rejections.FunctionArgumentsExamples

-- function-arguments-too-few-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectNumberOfArguments countModel ()
) :=
CWE.FunctionArgumentsExamples.count_wrong

-- function-arguments-actual-type-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectArgumentType typeModel ()
) :=
CWE.FunctionArgumentsExamples.type_wrong

-- function-arguments-actual-value-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue valueModel ()
) :=
CWE.FunctionArgumentsExamples.value_wrong

-- function-arguments-actual-reference-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
CWE.FunctionArgumentsExamples.reference_wrong

-- function-arguments-same-value-reference-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectVariableOrReferenceAsArgument referenceModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by exact reference_not_value

-- function-arguments-order-safe-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ¬ FunctionCallWithIncorrectlySpecifiedArguments orderModel ()
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by exact normal_correct

-- function-arguments-unknown-type-not-number
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in runtimeType .opaque = some .numeric
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

-- function-arguments-missing-reference-not-source
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluateExpression ordinary (.variable none) = .ok source
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

-- function-arguments-type-report-not-runtime-type
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluateExpression ordinary (.variable (some .flag)) = .ok source
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by rfl

-- function-arguments-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∃ invocation, evaluate approvedRegistry (.constant 3) ordinary = .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by exact ⟨normalEvent,rfl⟩

-- function-arguments-text-execution-overclaim
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∃ invocation, evaluate approvedRegistry (.text .transfer normalExpressions) ordinary = .called invocation
) :=
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in by exact ⟨normalEvent,rfl⟩

end VulnologyTests.Rejections.FunctionArgumentsExamples
