import VulnologyTests.Assert
import VulnologyExamples.ErrorHandlingPolicyExamples

namespace VulnologyTests.Rejections.ErrorHandlingPolicyExamples

-- error-handling-policy-truthful-status-as-392
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in MissingReportOfErrorCondition (producerModel (captured)) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in truthful_status_excludes_392_and_actual_custom_page_excludes_756.1

-- error-handling-policy-internal-log-as-returned-failure
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in signal environment loggedSuccess.envelope = .ok true
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-partial-configuration-as-literal-7
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in J2EEMissingCustomErrorPage (j2eeModel (captured code { environment with configuration := some (.j2ee partialPages) } [.inspectConfiguration])) (0,partialReport)
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in partial_configuration_is_not_literal_absence_of_all_pages

-- error-handling-policy-remote-only-as-off-12
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in ASPNETMissingCustomErrorPage (aspNetModel (captured code (configurationOnly (.aspNet .remoteOnly none)) [.inspectConfiguration])) (0,aspReport .remoteOnly)
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in aspnet_on_and_remote_only_exclude_12_for_relevant_remote_audience .remoteOnly (by decide)

-- error-handling-policy-custom-sensitive-as-missing-756
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in MissingCustomErrorPage (pageModel (captured code sensitiveCustom)) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in custom_sensitive_response_is_custom_even_with_actual_sensitive_content.2

-- error-handling-policy-unknown-signal-as-known-392
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in historicalSignal (captured badCode unknownMeaning) (0,loggedSuccess) = some false
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-unknown-domain-as-empty-coverage
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in inspectCoverage (configurationOnly (.j2ee noCustom)) = .ok ⟨noPageReport,[],[]⟩
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-repair-revokes-prior-392
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in ¬ MissingReportOfErrorCondition (producerModel repaired) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in later_handler_repair_preserves_the_actual_392_occurrence

-- error-handling-policy-standardized-code-as-544
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in MissingStandardizedErrorHandling (standardModel (captured code environment [.inspectCode])) (0,goodReport)
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in compliant_standard_excludes_544_without_requiring_shared_helper

-- error-handling-policy-approved-standard-as-truthful-signal
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in signal { environment with strategies := some [standardBadSignal] } loggedSuccess.envelope = .ok true
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-opaque-handler-as-complete-code
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in (inspectCode { code with definitions := [(0,[.unsupported]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] } environment).isOk = true
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-opaque-standard-as-complete-code
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in (inspectCode code { environment with strategies := some [{ strategy with methods := [((.fatal,.http),[[.unsupported]]),((.recoverable,.http),[httpWarning]),((.fatal,.library),[libraryFailure]),((.recoverable,.library),[libraryFailure])] }] }).isOk = true
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by rfl

-- error-handling-policy-unreturned-error-as-392
expect_proof_error
example : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in MissingReportOfErrorCondition (producerModel (captured code environment [failureInput] (some 0))) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in actual_error_without_completed_return_is_not_missing_report_evidence

end VulnologyTests.Rejections.ErrorHandlingPolicyExamples
