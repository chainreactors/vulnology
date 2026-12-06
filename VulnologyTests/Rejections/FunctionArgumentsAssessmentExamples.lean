import VulnologyTests.Assert
import VulnologyExamples.FunctionArgumentsAssessmentExamples

namespace VulnologyTests.Rejections.FunctionArgumentsAssessmentExamples

-- argument-component-reject-equal-values-repair-reference
expect_proof_error
example : (
open CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .references transfer referenceEvent.arguments = true
) :=
by rfl

-- argument-component-reject-wrong-value-implies-wrong-reference
expect_proof_error
example : (
open CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .references transfer valueEvent.arguments = false
) :=
by rfl

-- argument-component-reject-extra-operand-invents-type-constraint
expect_proof_error
example : (
open CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .types one [source, flag] = false
) :=
by rfl

-- argument-component-reject-literal-invents-reference
expect_proof_error
example : (
open CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .references transfer [literal, destination] = false
) :=
by rfl

end VulnologyTests.Rejections.FunctionArgumentsAssessmentExamples
