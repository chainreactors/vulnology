import VulnologyExamples.LineHeaderLogExamples

namespace VulnologyTests.Proofs.LineHeaderLogExamples

theorem line_output_crlf_unneutralized : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization crlf crlfRecord
) :=
CWE.LineHeaderLogExamples.crlf_input_is_unneutralized

theorem line_output_lf_only_crlf_policy : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization crlf lfRecord
) :=
CWE.LineHeaderLogExamples.lf_only_policy_is_crlf_weakness

theorem line_output_lf_not_http : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperHTTPHeaderNeutralization http lfRecord
) :=
CWE.LineHeaderLogExamples.lf_environment_is_not_http

theorem line_output_http_request_header : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http requestHeader
) :=
CWE.LineHeaderLogExamples.request_header_is_covered

theorem line_output_http_response_header : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http responseHeader
) :=
CWE.LineHeaderLogExamples.response_header_is_covered

theorem line_output_http_percent_decode : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (evaluate encodedHeader).output = some encodedHeaderWire ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ = some (1,6) ∧
    ImproperHTTPHeaderNeutralization http encodedHeader
) :=
CWE.LineHeaderLogExamples.percent_is_decoded_before_header_use

theorem line_output_percent_no_implicit_decode : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in decode .rawOctets encodedButRaw.bytes ≠ decode .selectedPercent encodedButRaw.bytes ∧
    ¬ residualUse.Failure encodedButRaw
) :=
CWE.LineHeaderLogExamples.percent_without_decode_is_not_a_crlf_value

theorem line_output_http_tab_continuation : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http continuationHeader ∧
    ¬ ImproperCRLFNeutralization crlf continuationHeader
) :=
CWE.LineHeaderLogExamples.http_tab_context_is_not_restricted_to_crlf_output

theorem line_output_http_interior_ows_safe : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in meaning interiorOWSWire = some [[65,9,32,66]] ∧ ¬ residualUse.Failure interiorOWS
) :=
CWE.LineHeaderLogExamples.ordinary_header_ows_remains_data

theorem line_output_http_encoded_tab : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in sourceSpan encodedTabWire ⟨.value,2,1⟩ = some (0,3) ∧
    ImproperHTTPHeaderNeutralization http encodedTab
) :=
CWE.LineHeaderLogExamples.encoded_tab_requires_actual_decode_and_header_context

theorem line_output_external_log_written : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperLogNeutralization logging crlfLog
) :=
CWE.LineHeaderLogExamples.external_crlf_is_written_without_any_reader

theorem line_output_log_non_crlf_special : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperLogNeutralization logging semicolonLog ∧
    ¬ ImproperCRLFNeutralization crlf semicolonLog
) :=
CWE.LineHeaderLogExamples.log_special_elements_are_not_limited_to_crlf

theorem line_output_literal_lf_not_control : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in crlf.HasCRLF mixedWire ⟨.parameter,0,2⟩ ∧
    ImproperLogNeutralization logging mixedLog ∧
    ¬ ImproperCRLFNeutralization crlf mixedLog
) :=
CWE.LineHeaderLogExamples.literal_lf_cannot_borrow_semicolon_control_semantics

theorem line_output_log_construct_display_not_write : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperLogNeutralization logging constructOnly ∧
    ¬ ImproperLogNeutralization logging displayOnly
) :=
CWE.LineHeaderLogExamples.constructing_or_displaying_is_not_writing_a_log

theorem line_output_http_agent_without_header : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperHTTPHeaderNeutralization http displayOnly
) :=
CWE.LineHeaderLogExamples.http_agent_without_header_inclusion_is_not_113

theorem line_output_log_internal_origin : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperLogNeutralization logging internalLog
) :=
CWE.LineHeaderLogExamples.internal_log_does_not_borrow_external_origin

theorem line_output_correct_neutralization : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ residualUse.Failure quotedLog ∧
    ¬ ImproperCRLFNeutralization crlf quotedLog ∧
    ¬ ImproperHTTPHeaderNeutralization http quotedLog ∧
    ¬ ImproperLogNeutralization logging quotedLog
) :=
CWE.LineHeaderLogExamples.correctly_neutralized_tokens_exclude_all_three

theorem line_output_first_only_neutralization : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization crlf firstOnly ∧ ImproperLogNeutralization logging firstOnly
) :=
CWE.LineHeaderLogExamples.neutralizing_only_the_first_occurrence_is_insufficient

theorem line_output_crlf_not_special_here : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ residualUse.Failure dataCRLF
) :=
CWE.LineHeaderLogExamples.crlf_presence_without_control_semantics_is_not_a_weakness

theorem line_output_legal_ordinary_input : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (evaluate ordinary).error = none ∧
    (evaluate ordinary).events = [.logWritten 1 ⟨4,.crlfRecords⟩ ordinaryWire] ∧
    ¬ residualUse.Failure ordinary
) :=
CWE.LineHeaderLogExamples.legal_ordinary_value_is_accepted_and_written

theorem line_output_log_fail_before_commit : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (evaluate failBefore).error = some .writerFailure ∧
    (evaluate failBefore).events = [.failed .writerFailure] ∧
    ¬ ImproperLogNeutralization logging failBefore
) :=
CWE.LineHeaderLogExamples.failed_before_commit_creates_no_log_write

theorem line_output_log_fail_after_commit : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (evaluate failAfter).error = some .writerFailure ∧
    (evaluate failAfter).events = [.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire,.failed .writerFailure] ∧
    ImproperLogNeutralization logging failAfter
) :=
CWE.LineHeaderLogExamples.failed_after_commit_preserves_actual_log_effect

theorem line_output_exact_input_errors : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in evaluate unknownCodec = failed .unknownEncoding ∧
    evaluate unsupportedCodec = failed .unsupportedEncoding ∧
    evaluate badEscape = failed .malformedEscape ∧
    evaluate unknownFormat = failed .unknownFormat ∧
    evaluate invalidOctet = failed .invalidOctet
) :=
CWE.LineHeaderLogExamples.unknown_inputs_preserve_exact_errors_without_output

theorem line_output_prior_audit_and_error : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (perform failAfter priorAudit).1 = evaluate failAfter ∧
    (perform failAfter priorAudit).2 = priorAudit ++ [⟨1,summarize (evaluate failAfter)⟩] ∧
    (perform failAfter priorAudit).2.length = 2 ∧
    summarize (evaluate failAfter) = ⟨some .writerFailure,[.logWrite,.failure .writerFailure]⟩
) :=
CWE.LineHeaderLogExamples.error_keeps_prior_audit_and_written_effects

theorem line_output_template_has_no_input_origin : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in sourceSpan continuationWire ⟨.line,0,2⟩ = none ∧
    sourceSpan continuationWire ⟨.value,2,1⟩ = some (0,1)
) :=
CWE.LineHeaderLogExamples.source_span_cannot_borrow_template_crlf

theorem line_output_stronger_parser_evidence : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in boundaryModel.Failure .line crlfRecord
) :=
CWE.LineHeaderLogExamples.finite_parser_change_is_additional_evidence

theorem line_output_http_space_continuation : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http spaceHeader
) :=
CWE.LineHeaderLogExamples.leading_space_uses_the_same_continuation_grammar

theorem line_output_http_malformed_framing : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in parseHeader [.syntax 65,.syntax 9] = none
) :=
CWE.LineHeaderLogExamples.malformed_header_context_has_no_fabricated_interpretation

theorem line_output_cannot_borrow_source_or_event : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in Event.headerIncluded 2 .request crlfRecordWire ∉ (evaluate requestHeader).events ∧
    Event.headerIncluded 1 .response crlfRecordWire ∉ (evaluate requestHeader).events ∧
    Event.logWritten 1 ⟨4,.lfRecords⟩ firstOnlyWire ∉ (evaluate crlfLog).events ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ ≠ some (1,2)
) :=
CWE.LineHeaderLogExamples.another_occurrence_direction_or_output_cannot_supply_an_event

theorem line_output_parser_not_required : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization withoutParser crlfRecord ∧
    (withoutParser.use.boundary.parse crlfRecordWire).outcome = none
) :=
CWE.LineHeaderLogExamples.unavailable_parser_does_not_erase_unneutralized_crlf

end VulnologyTests.Proofs.LineHeaderLogExamples
