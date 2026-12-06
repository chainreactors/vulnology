/-! Source-level checks reuse the existing whole finite inputs and their proved
semantic boundaries. They add no decoder, parser, effect machine or classifier. -/
namespace SourceLineHeaderLogExamples

open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples

/-- A nonempty, ordered prior history includes an old error and unrelated actual
events. It is data to retain, not evidence that earlier invocations were safe. -/
def priorAudit : List Audit :=
  [⟨41,⟨some .malformedEscape,[.failure .malformedEscape]⟩⟩,
   ⟨42,⟨none,[.header .response,.logWrite]⟩⟩]

def noAgentHeader : Input := {requestHeader with httpAgent := none}

theorem exact_decoded_spans_and_raw_mode :
    (SourceLineHeaderLog.perform encodedHeader priorAudit).1.evaluation.output = some encodedHeaderWire ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ = some (1,6) ∧
    sourceSpan encodedHeaderWire ⟨.line,1,2⟩ ≠ some (1,2) ∧
    (SourceLineHeaderLog.perform encodedButRaw priorAudit).1.evaluation = evaluate encodedButRaw :=
  ⟨by decide,by decide,by decide,rfl⟩

theorem both_header_directions_keep_their_actual_events :
    (SourceLineHeaderLog.perform requestHeader priorAudit).1.evaluation.events =
      [.headerIncluded 1 .request crlfRecordWire] ∧
    (SourceLineHeaderLog.perform responseHeader priorAudit).1.evaluation.events =
      [.headerIncluded 1 .response crlfRecordWire] ∧
    ImproperHTTPHeaderNeutralization http requestHeader ∧
    ImproperHTTPHeaderNeutralization http responseHeader :=
  ⟨by decide,by decide,request_header_is_covered,response_header_is_covered⟩

theorem continuation_and_template_origins_remain_distinct :
    sourceSpan (rawWire .headerHT [9,65]) ⟨.line,0,2⟩ = none ∧
    sourceSpan (rawWire .headerHT [9,65]) ⟨.value,2,1⟩ = some (0,1) ∧
    ImproperHTTPHeaderNeutralization http spaceHeader ∧
    ¬ ImproperHTTPHeaderNeutralization http interiorOWS ∧
    parseHeader [.syntax 65,.syntax 9] = none :=
  ⟨by decide,by decide,leading_space_uses_the_same_continuation_grammar,
   (fun bad => ordinary_header_ows_remains_data.2
     (http_header_failure_implies_residual_special_element bad)),rfl⟩

theorem no_agent_is_not_an_unknown_safe_default :
    noAgentHeader.httpAgent = none ∧
    (SourceLineHeaderLog.perform noAgentHeader priorAudit).1.evaluation = evaluate requestHeader ∧
    ¬ ImproperHTTPHeaderNeutralization http noAgentHeader :=
  ⟨rfl,rfl,no_agent_excludes_http noAgentHeader rfl⟩

theorem log_failure_timing_keeps_complete_outcomes :
    (SourceLineHeaderLog.perform failBefore priorAudit).1.evaluation =
      ⟨some crlfRecordWire,[.failed .writerFailure],some .writerFailure⟩ ∧
    (SourceLineHeaderLog.perform failAfter priorAudit).1.evaluation =
      ⟨some crlfRecordWire,[.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire,.failed .writerFailure],some .writerFailure⟩ ∧
    ¬ ImproperLogNeutralization logging failBefore ∧
    ImproperLogNeutralization logging failAfter :=
  ⟨by decide,by decide,failed_before_commit_creates_no_log_write.2.2,
   failed_after_commit_preserves_actual_log_effect.2.2⟩

theorem source_origin_is_bound_without_claiming_a_wire_change :
    (SourceLineHeaderLog.perform internalLog priorAudit).1.source.origin = .internal ∧
    (SourceLineHeaderLog.perform internalLog priorAudit).1.evaluation = evaluate crlfLog ∧
    ¬ ImproperLogNeutralization logging internalLog ∧
    ImproperLogNeutralization logging crlfLog :=
  ⟨rfl,rfl,internal_log_does_not_borrow_external_origin,external_crlf_is_written_without_any_reader⟩

theorem errors_are_exact_without_output_fallbacks :
    (SourceLineHeaderLog.perform unknownCodec priorAudit).1.evaluation = failed .unknownEncoding ∧
    (SourceLineHeaderLog.perform unsupportedCodec priorAudit).1.evaluation = failed .unsupportedEncoding ∧
    (SourceLineHeaderLog.perform badEscape priorAudit).1.evaluation = failed .malformedEscape ∧
    (SourceLineHeaderLog.perform unknownFormat priorAudit).1.evaluation = failed .unknownFormat ∧
    (SourceLineHeaderLog.perform invalidOctet priorAudit).1.evaluation = failed .invalidOctet :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem existing_finite_context_distinctions_are_preserved :
    ImproperCRLFNeutralization crlf (SourceLineHeaderLog.perform lfRecord priorAudit).1.source ∧
    ¬ ImproperHTTPHeaderNeutralization http (SourceLineHeaderLog.perform lfRecord priorAudit).1.source ∧
    ImproperLogNeutralization logging (SourceLineHeaderLog.perform semicolonLog priorAudit).1.source ∧
    ¬ ImproperCRLFNeutralization crlf (SourceLineHeaderLog.perform mixedLog priorAudit).1.source ∧
    ¬ residualUse.Failure (SourceLineHeaderLog.perform quotedLog priorAudit).1.source ∧
    ImproperLogNeutralization logging (SourceLineHeaderLog.perform firstOnly priorAudit).1.source :=
  ⟨lf_only_policy_is_crlf_weakness,lf_environment_is_not_http,
   log_special_elements_are_not_limited_to_crlf.1,
   literal_lf_cannot_borrow_semicolon_control_semantics.2.2,
   correctly_neutralized_tokens_exclude_all_three.1,
   neutralizing_only_the_first_occurrence_is_insufficient.2⟩

end SourceLineHeaderLogExamples
