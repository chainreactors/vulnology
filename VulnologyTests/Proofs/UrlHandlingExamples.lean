import VulnologyExamples.UrlHandlingExamples

namespace VulnologyTests.Proofs.UrlHandlingExamples

theorem url_handling_omitted_encoded : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) escaped
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in omitted_encoded_input

theorem url_handling_omitted_mixed : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) mixed
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in omitted_partially_encoded_input

theorem url_handling_double_error : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.repeated .uriComponent))) nested
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in double_changes_url_handling

theorem url_handling_wrong_form : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .formComponent (evaluate (.single .uriComponent))) form
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in wrong_form_dialect

theorem url_handling_wrong_uri : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.single .formComponent))) form
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in wrong_uri_dialect

theorem url_handling_reject_all : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .reject)) escaped
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in rejecting_everything_is_not_correct

theorem url_handling_unchanged_double : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ¬ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.repeated .uriComponent))) escaped
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in repeated_unchanged_output_no_177

theorem url_handling_plain_omission : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ¬ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) ⟨12,some [97]⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in plain_omission_no_177

theorem url_handling_malformed_actual : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate (.single .uriComponent) malformed).outcome = .error (.codec (.invalidHex 1)) ∧ (evaluate (.single .uriComponent) malformed).decoding = some ⟨[],some (0,.codec (.invalidHex 1))⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in malformed_rejection_preserves_actual_error

theorem url_handling_malformed_not_weakness : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in encoded [37,71,48,37,54,49] = true ∧ ¬ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.single .uriComponent))) malformed
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in malformed_encoded_input_no_177

theorem url_handling_omission_not_decoding : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate .omit escaped).decoding = none
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in omitted_performs_no_decoding

theorem url_handling_actual_decoding : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∃ execution, (evaluate (.single .uriComponent) escaped).decoding = some execution ∧ execution.events.length = 1 ∧ execution.failure = none
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in real_decoding_is_recorded

theorem url_handling_known_empty : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate (.single .uriComponent) ⟨1,some []⟩).outcome = .value []
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in empty_is_known

theorem url_handling_unknown : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate (.single .uriComponent) ⟨1,none⟩).outcome = .error .unknownInput
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in absent_is_unknown

theorem url_handling_invalid_byte : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate (.single .uriComponent) ⟨1,some [256]⟩).outcome = .error (.codec (.invalidByte 0))
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in invalid_byte_remains_error

theorem url_handling_audit_error : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∀ history : List Audit, (execute (evaluate (.single .uriComponent)) malformed history).2 = history ++ [⟨11,.error (.codec (.invalidHex 1))⟩]
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in history_and_error_remain

theorem url_handling_all_single_outcomes : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∀ dialect request, (evaluate (.single dialect) request).outcome = approvedOutcome dialect request.bytes
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in single_outcome

theorem url_handling_all_single_no_177 : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∀ dialect request, ¬ImproperHandlingOfUrlEncoding (model dialect (evaluate (.single dialect))) request
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in single_correct_no_177

theorem url_handling_unknown_no_177 : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∀ dialect operation occurrence, ¬ImproperHandlingOfUrlEncoding (model dialect operation) ⟨occurrence,none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in unknown_input_no_177

end VulnologyTests.Proofs.UrlHandlingExamples
