import VulnologyTests.Assert
import VulnologyExamples.MissingHandlerExamples

namespace VulnologyTests.Rejections.MissingHandlerExamples

-- missing-handler-reject-missing-binding-is-fully-provided
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ProvidedAllRequired policy missingBinding
) :=
by exact CWE.MissingHandlerExamples.original_policy_has_positive_full_domain_provision

-- missing-handler-reject-missing-definition-is-fully-provided
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ProvidedAllRequired policy missingDefinition
) :=
by exact CWE.MissingHandlerExamples.original_policy_has_positive_full_domain_provision

-- missing-handler-reject-unknown-binding-is-fully-provided
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ProvidedAllRequired policy ambiguousBinding
) :=
by exact CWE.MissingHandlerExamples.unknown_binding_is_not_positive_full_domain_provision

-- missing-handler-reject-unknown-definition-is-fully-provided
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ProvidedAllRequired policy ambiguousDefinition
) :=
by exact CWE.MissingHandlerExamples.unknown_definition_is_not_positive_full_domain_provision

-- missing-handler-reject-missing-without-throw-is-actual-throw
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ActualThrownMissing noThrowCall
) :=
by exact CWE.MissingHandlerExamples.actual_throw_and_missing_same_catch_is_extended_witness

-- missing-handler-reject-outer-caught-is-actual-missing
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in ActualThrownMissing outerCatchCall
) :=
by exact CWE.MissingHandlerExamples.actual_throw_and_missing_same_catch_is_extended_witness

-- missing-handler-reject-empty-body-is-not-implemented
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in policy.implemented emptyInline (.inline []) = some false
) :=
by exact CWE.MissingHandlerExamples.present_empty_inline_is_implemented_not_automatic_safety.2.1

-- missing-handler-reject-swallowed-is-missing-handler
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation CWE.MissingHandlerExamples in MissingHandler catches noActionCatches
) :=
by exact CWE.MissingHandlerExamples.missing_specific_catch_is_static_missing

end VulnologyTests.Rejections.MissingHandlerExamples
