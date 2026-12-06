/-! One finite direct-Lean source for CWE-93/113/117. The caller supplies the
entire already approved token-protocol Input; no HTTP/logger/host parser or
source-origin inference is introduced. A snapshot is necessary: origin and
httpAgent affect semantic classification but are not read by evaluate. -/
namespace SourceLineHeaderLog

open CWE CWE.LineHeaderLogProtocol

structure Observation where
  source : Input
  evaluation : Evaluation
  deriving DecidableEq

/-- Associate the same complete input with the complete original result and
unchanged audit. This helper does not decode, render, classify or execute. -/
def capture (input : Input) (actual : Evaluation × List Audit) : Observation × List Audit :=
  (⟨input,actual.1⟩,actual.2)

/-- Execute the existing protocol exactly once, preserving all fields. -/
def perform (input : Input) (history : List Audit) : Observation × List Audit :=
  capture input (CWE.LineHeaderLogProtocol.perform input history)

theorem complete_preservation (input : Input) (history : List Audit) :
    perform input history =
      (⟨input,evaluate input⟩,history ++ [⟨input.occurrence,summarize (evaluate input)⟩]) := rfl

theorem same_source_classifications (input : Input) (history : List Audit) :
    (ImproperCRLFNeutralization crlf (perform input history).1.source ↔
      ImproperCRLFNeutralization crlf input) ∧
    (ImproperHTTPHeaderNeutralization http (perform input history).1.source ↔
      ImproperHTTPHeaderNeutralization http input) ∧
    (ImproperLogNeutralization logging (perform input history).1.source ↔
      ImproperLogNeutralization logging input) := ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end SourceLineHeaderLog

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

/-! Complete finite source controls. These reuse the original evaluator and
append-only transport. Each changed program is compared on the same caller
Input and old history; its captured source records any intentional rewrite. -/
namespace SourceLineHeaderLogMutants

open CWE CWE.LineHeaderLogProtocol SourceLineHeaderLog

/-- Run a changed input through the original protocol, retaining that actual
input, complete output/error/events and original audit. -/
def alteredInput (change : Input → Input) (input : Input) (history : List Audit) :
    Observation × List Audit :=
  let actual := change input
  capture actual (CWE.LineHeaderLogProtocol.perform actual history)

/-- A changed result uses the original redacted audit, not a second ledger. -/
def alteredResult (change : Evaluation → Evaluation) (input : Input) (history : List Audit) :
    Observation × List Audit :=
  capture input (AuditedEvaluation.record summarize input.occurrence (change (evaluate input)) history)

/-- Map every wire in output and actual events together, preserving the rest
of each event and the typed error. No decoder or writer is reimplemented. -/
def mapWires (change : Wire → Wire) (evaluation : Evaluation) : Evaluation :=
  {evaluation with
    output := evaluation.output.map change
    events := evaluation.events.map fun event => match event with
      | .headerIncluded occurrence direction wire => .headerIncluded occurrence direction (change wire)
      | .logWritten occurrence log wire => .logWritten occurrence log (change wire)
      | .displayed occurrence wire => .displayed occurrence (change wire)
      | .failed reason => .failed reason}

def unitOrigins (wire : Wire) : Wire :=
  {wire with data := wire.data.zipIdx.map fun row => {row.1 with origin := some (row.2,1)}}

def templateOrigins (wire : Wire) : Wire :=
  {wire with data := wire.data.zipIdx.map fun row =>
    {row.1 with origin := match row.1.origin with
      | none => some (row.2,1)
      | some origin => some origin}}

def rawInsteadOfDecoded (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with encoding := .rawOctets}) input history

def unitDecodedOrigins (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (mapWires unitOrigins) input history

def inventTemplateOrigin (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (mapWires templateOrigins) input history

def responseAsRequest (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .request}) input history

def requestAsResponse (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .response}) input history

def displayAsHeader (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .header .request}) input history

def constructionAsWrite (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with target := .log 4}) input history

/-- Metadata alone changes. The original wire, events and audit remain exactly
as evaluated; claiming a wire difference from this rewrite would be incorrect. -/
def externalizeOrigin (input : Input) (history : List Audit) : Observation × List Audit :=
  let actual := SourceLineHeaderLog.perform input history
  ({actual.1 with source := {input with origin := .external}},actual.2)

def inventHTTPAgent (input : Input) (history : List Audit) : Observation × List Audit :=
  let actual := SourceLineHeaderLog.perform input history
  ({actual.1 with source := {input with httpAgent := some 7}},actual.2)

def rewriteOccurrence (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with occurrence := source.occurrence + 1}) input history

def failBeforeAsCommit (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with writing := .commit}) input history

def failAfterAsBefore (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => {source with writing := .failBeforeCommit}) input history

def dropError (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with error := none}) input history

def dropEvents (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with events := []}) input history

def dropOutput (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun evaluation => {evaluation with output := none}) input history

def eraseHistory (input : Input) (_history : List Audit) : Observation × List Audit :=
  SourceLineHeaderLog.perform input []

def eraseNewAudit (input : Input) (history : List Audit) : Observation × List Audit :=
  ((SourceLineHeaderLog.perform input history).1,history)

def unknownEncodingAsRaw (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => match source.encoding with
    | .unknown => {source with encoding := .rawOctets}
    | .rawOctets | .selectedPercent | .unsupported _ => source) input history

def unknownFormatAsLiteralData (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredInput (fun source => match source.format with
    | none => {source with format := some .literalData}
    | some _ => source) input history

def rejectAll (input : Input) (history : List Audit) : Observation × List Audit :=
  alteredResult (fun _ => failed .writerFailure) input history

end SourceLineHeaderLogMutants

/-! Generated complete finite source counterexamples; every theorem retains
both complete runs on the same full caller Input and nonempty prior audit.
Generation does not establish a proof; ordinary Lean must check all roots. -/
namespace SourceLineHeaderLogCounterexamples

open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples SourceLineHeaderLogExamples SourceLineHeaderLogMutants

theorem rawInsteadOfDecoded_has_complete_counterexample :
(SourceLineHeaderLogMutants.rawInsteadOfDecoded encodedHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨{encodedHeader with encoding := .rawOctets},evaluate ({encodedHeader with encoding := .rawOctets})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({encodedHeader with encoding := .rawOctets}).occurrence,summarize (evaluate ({encodedHeader with encoding := .rawOctets}))⟩]) ∧
SourceLineHeaderLog.perform encodedHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨encodedHeader,evaluate encodedHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(encodedHeader).occurrence,summarize (evaluate encodedHeader)⟩]) ∧
(SourceLineHeaderLogMutants.rawInsteadOfDecoded encodedHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform encodedHeader SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.rawInsteadOfDecoded encodedHeader SourceLineHeaderLogExamples.priorAudit).1.evaluation.output ≠ some encodedHeaderWire) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem unitDecodedOrigins_has_complete_counterexample :
(SourceLineHeaderLogMutants.unitDecodedOrigins encodedHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨encodedHeader,mapWires unitOrigins (evaluate encodedHeader)⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(encodedHeader).occurrence,summarize (mapWires unitOrigins (evaluate encodedHeader))⟩]) ∧
SourceLineHeaderLog.perform encodedHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨encodedHeader,evaluate encodedHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(encodedHeader).occurrence,summarize (evaluate encodedHeader)⟩]) ∧
(SourceLineHeaderLogMutants.unitDecodedOrigins encodedHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform encodedHeader SourceLineHeaderLogExamples.priorAudit ∧
(sourceSpan (unitOrigins encodedHeaderWire) ⟨.line,1,2⟩ = some (1,2) ∧ sourceSpan encodedHeaderWire ⟨.line,1,2⟩ = some (1,6)) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem inventTemplateOrigin_has_complete_counterexample :
(SourceLineHeaderLogMutants.inventTemplateOrigin continuationHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨continuationHeader,mapWires templateOrigins (evaluate continuationHeader)⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(continuationHeader).occurrence,summarize (mapWires templateOrigins (evaluate continuationHeader))⟩]) ∧
SourceLineHeaderLog.perform continuationHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨continuationHeader,evaluate continuationHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(continuationHeader).occurrence,summarize (evaluate continuationHeader)⟩]) ∧
(SourceLineHeaderLogMutants.inventTemplateOrigin continuationHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform continuationHeader SourceLineHeaderLogExamples.priorAudit ∧
(sourceSpan (templateOrigins continuationWire) ⟨.line,0,2⟩ = some (0,2) ∧ sourceSpan continuationWire ⟨.line,0,2⟩ = none) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem responseAsRequest_has_complete_counterexample :
(SourceLineHeaderLogMutants.responseAsRequest responseHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨{responseHeader with target := .header .request},evaluate ({responseHeader with target := .header .request})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({responseHeader with target := .header .request}).occurrence,summarize (evaluate ({responseHeader with target := .header .request}))⟩]) ∧
SourceLineHeaderLog.perform responseHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨responseHeader,evaluate responseHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(responseHeader).occurrence,summarize (evaluate responseHeader)⟩]) ∧
(SourceLineHeaderLogMutants.responseAsRequest responseHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform responseHeader SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.responseAsRequest responseHeader SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [.headerIncluded 1 .request crlfRecordWire]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem requestAsResponse_has_complete_counterexample :
(SourceLineHeaderLogMutants.requestAsResponse requestHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨{requestHeader with target := .header .response},evaluate ({requestHeader with target := .header .response})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({requestHeader with target := .header .response}).occurrence,summarize (evaluate ({requestHeader with target := .header .response}))⟩]) ∧
SourceLineHeaderLog.perform requestHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨requestHeader,evaluate requestHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(requestHeader).occurrence,summarize (evaluate requestHeader)⟩]) ∧
(SourceLineHeaderLogMutants.requestAsResponse requestHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform requestHeader SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.requestAsResponse requestHeader SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [.headerIncluded 1 .response crlfRecordWire]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem displayAsHeader_has_complete_counterexample :
(SourceLineHeaderLogMutants.displayAsHeader displayOnly SourceLineHeaderLogExamples.priorAudit) =
  (⟨{displayOnly with target := .header .request},evaluate ({displayOnly with target := .header .request})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({displayOnly with target := .header .request}).occurrence,summarize (evaluate ({displayOnly with target := .header .request}))⟩]) ∧
SourceLineHeaderLog.perform displayOnly SourceLineHeaderLogExamples.priorAudit =
  (⟨displayOnly,evaluate displayOnly⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(displayOnly).occurrence,summarize (evaluate displayOnly)⟩]) ∧
(SourceLineHeaderLogMutants.displayAsHeader displayOnly SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform displayOnly SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.displayAsHeader displayOnly SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [.headerIncluded 1 .request crlfRecordWire] ∧ (evaluate displayOnly).events = [.displayed 1 crlfRecordWire]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem constructionAsWrite_has_complete_counterexample :
(SourceLineHeaderLogMutants.constructionAsWrite constructOnly SourceLineHeaderLogExamples.priorAudit) =
  (⟨{constructOnly with target := .log 4},evaluate ({constructOnly with target := .log 4})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({constructOnly with target := .log 4}).occurrence,summarize (evaluate ({constructOnly with target := .log 4}))⟩]) ∧
SourceLineHeaderLog.perform constructOnly SourceLineHeaderLogExamples.priorAudit =
  (⟨constructOnly,evaluate constructOnly⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(constructOnly).occurrence,summarize (evaluate constructOnly)⟩]) ∧
(SourceLineHeaderLogMutants.constructionAsWrite constructOnly SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform constructOnly SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.constructionAsWrite constructOnly SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire] ∧ (evaluate constructOnly).events = []) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem externalizeOrigin_has_complete_counterexample :
(SourceLineHeaderLogMutants.externalizeOrigin internalLog SourceLineHeaderLogExamples.priorAudit) =
  (⟨{internalLog with origin := .external},evaluate internalLog⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(internalLog).occurrence,summarize (evaluate internalLog)⟩]) ∧
SourceLineHeaderLog.perform internalLog SourceLineHeaderLogExamples.priorAudit =
  (⟨internalLog,evaluate internalLog⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(internalLog).occurrence,summarize (evaluate internalLog)⟩]) ∧
(SourceLineHeaderLogMutants.externalizeOrigin internalLog SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform internalLog SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.externalizeOrigin internalLog SourceLineHeaderLogExamples.priorAudit).1.evaluation = evaluate internalLog ∧ ImproperLogNeutralization logging (SourceLineHeaderLogMutants.externalizeOrigin internalLog SourceLineHeaderLogExamples.priorAudit).1.source ∧ ¬ ImproperLogNeutralization logging internalLog) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (⟨rfl,external_crlf_is_written_without_any_reader,internal_log_does_not_borrow_external_origin⟩)

theorem inventHTTPAgent_has_complete_counterexample :
(SourceLineHeaderLogMutants.inventHTTPAgent noAgentHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨{noAgentHeader with httpAgent := some 7},evaluate noAgentHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(noAgentHeader).occurrence,summarize (evaluate noAgentHeader)⟩]) ∧
SourceLineHeaderLog.perform noAgentHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨noAgentHeader,evaluate noAgentHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(noAgentHeader).occurrence,summarize (evaluate noAgentHeader)⟩]) ∧
(SourceLineHeaderLogMutants.inventHTTPAgent noAgentHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform noAgentHeader SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.inventHTTPAgent noAgentHeader SourceLineHeaderLogExamples.priorAudit).1.evaluation = evaluate noAgentHeader ∧ ImproperHTTPHeaderNeutralization http (SourceLineHeaderLogMutants.inventHTTPAgent noAgentHeader SourceLineHeaderLogExamples.priorAudit).1.source ∧ ¬ ImproperHTTPHeaderNeutralization http noAgentHeader) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (⟨rfl,request_header_is_covered,no_agent_excludes_http noAgentHeader rfl⟩)

theorem rewriteOccurrence_has_complete_counterexample :
(SourceLineHeaderLogMutants.rewriteOccurrence requestHeader SourceLineHeaderLogExamples.priorAudit) =
  (⟨{requestHeader with occurrence := requestHeader.occurrence + 1},evaluate ({requestHeader with occurrence := requestHeader.occurrence + 1})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({requestHeader with occurrence := requestHeader.occurrence + 1}).occurrence,summarize (evaluate ({requestHeader with occurrence := requestHeader.occurrence + 1}))⟩]) ∧
SourceLineHeaderLog.perform requestHeader SourceLineHeaderLogExamples.priorAudit =
  (⟨requestHeader,evaluate requestHeader⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(requestHeader).occurrence,summarize (evaluate requestHeader)⟩]) ∧
(SourceLineHeaderLogMutants.rewriteOccurrence requestHeader SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform requestHeader SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.rewriteOccurrence requestHeader SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [.headerIncluded 2 .request crlfRecordWire]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem failBeforeAsCommit_has_complete_counterexample :
(SourceLineHeaderLogMutants.failBeforeAsCommit failBefore SourceLineHeaderLogExamples.priorAudit) =
  (⟨{failBefore with writing := .commit},evaluate ({failBefore with writing := .commit})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({failBefore with writing := .commit}).occurrence,summarize (evaluate ({failBefore with writing := .commit}))⟩]) ∧
SourceLineHeaderLog.perform failBefore SourceLineHeaderLogExamples.priorAudit =
  (⟨failBefore,evaluate failBefore⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failBefore).occurrence,summarize (evaluate failBefore)⟩]) ∧
(SourceLineHeaderLogMutants.failBeforeAsCommit failBefore SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failBefore SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.failBeforeAsCommit failBefore SourceLineHeaderLogExamples.priorAudit).1.evaluation = ⟨some crlfRecordWire,[.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire],none⟩ ∧ (evaluate failBefore).events = [.failed .writerFailure]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem failAfterAsBefore_has_complete_counterexample :
(SourceLineHeaderLogMutants.failAfterAsBefore failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨{failAfter with writing := .failBeforeCommit},evaluate ({failAfter with writing := .failBeforeCommit})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({failAfter with writing := .failBeforeCommit}).occurrence,summarize (evaluate ({failAfter with writing := .failBeforeCommit}))⟩]) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.failAfterAsBefore failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.failAfterAsBefore failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation = ⟨some crlfRecordWire,[.failed .writerFailure],some .writerFailure⟩ ∧ (evaluate failAfter).events = [.logWritten 1 ⟨4,.crlfRecords⟩ crlfRecordWire,.failed .writerFailure]) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem dropError_has_complete_counterexample :
(SourceLineHeaderLogMutants.dropError failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨failAfter,{(evaluate failAfter) with error := none}⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize ({(evaluate failAfter) with error := none})⟩]) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.dropError failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.dropError failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.error = none ∧ (SourceLineHeaderLogMutants.dropError failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = (evaluate failAfter).events ∧ (evaluate failAfter).error = some .writerFailure) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem dropEvents_has_complete_counterexample :
(SourceLineHeaderLogMutants.dropEvents failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨failAfter,{(evaluate failAfter) with events := []}⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize ({(evaluate failAfter) with events := []})⟩]) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.dropEvents failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.dropEvents failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = [] ∧ (SourceLineHeaderLogMutants.dropEvents failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.error = some .writerFailure) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem dropOutput_has_complete_counterexample :
(SourceLineHeaderLogMutants.dropOutput failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨failAfter,{(evaluate failAfter) with output := none}⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize ({(evaluate failAfter) with output := none})⟩]) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.dropOutput failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.dropOutput failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.output = none ∧ (SourceLineHeaderLogMutants.dropOutput failAfter SourceLineHeaderLogExamples.priorAudit).1.evaluation.events = (evaluate failAfter).events) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem eraseHistory_has_complete_counterexample :
(SourceLineHeaderLogMutants.eraseHistory failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨failAfter,evaluate failAfter⟩,[] ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.eraseHistory failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.eraseHistory failAfter SourceLineHeaderLogExamples.priorAudit).2.length = 1 ∧ (SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit).2.length = 3) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem eraseNewAudit_has_complete_counterexample :
(SourceLineHeaderLogMutants.eraseNewAudit failAfter SourceLineHeaderLogExamples.priorAudit) =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit) ∧
SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit =
  (⟨failAfter,evaluate failAfter⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(failAfter).occurrence,summarize (evaluate failAfter)⟩]) ∧
(SourceLineHeaderLogMutants.eraseNewAudit failAfter SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.eraseNewAudit failAfter SourceLineHeaderLogExamples.priorAudit).2 = SourceLineHeaderLogExamples.priorAudit ∧ (SourceLineHeaderLog.perform failAfter SourceLineHeaderLogExamples.priorAudit).2.length = 3) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem unknownEncodingAsRaw_has_complete_counterexample :
(SourceLineHeaderLogMutants.unknownEncodingAsRaw unknownCodec SourceLineHeaderLogExamples.priorAudit) =
  (⟨{unknownCodec with encoding := .rawOctets},evaluate ({unknownCodec with encoding := .rawOctets})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({unknownCodec with encoding := .rawOctets}).occurrence,summarize (evaluate ({unknownCodec with encoding := .rawOctets}))⟩]) ∧
SourceLineHeaderLog.perform unknownCodec SourceLineHeaderLogExamples.priorAudit =
  (⟨unknownCodec,evaluate unknownCodec⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(unknownCodec).occurrence,summarize (evaluate unknownCodec)⟩]) ∧
(SourceLineHeaderLogMutants.unknownEncodingAsRaw unknownCodec SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform unknownCodec SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.unknownEncodingAsRaw unknownCodec SourceLineHeaderLogExamples.priorAudit).1.evaluation.error = none ∧ evaluate unknownCodec = failed .unknownEncoding) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem unknownFormatAsLiteralData_has_complete_counterexample :
(SourceLineHeaderLogMutants.unknownFormatAsLiteralData unknownFormat SourceLineHeaderLogExamples.priorAudit) =
  (⟨{unknownFormat with format := some .literalData},evaluate ({unknownFormat with format := some .literalData})⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨({unknownFormat with format := some .literalData}).occurrence,summarize (evaluate ({unknownFormat with format := some .literalData}))⟩]) ∧
SourceLineHeaderLog.perform unknownFormat SourceLineHeaderLogExamples.priorAudit =
  (⟨unknownFormat,evaluate unknownFormat⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(unknownFormat).occurrence,summarize (evaluate unknownFormat)⟩]) ∧
(SourceLineHeaderLogMutants.unknownFormatAsLiteralData unknownFormat SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform unknownFormat SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.unknownFormatAsLiteralData unknownFormat SourceLineHeaderLogExamples.priorAudit).1.evaluation.error = none ∧ evaluate unknownFormat = failed .unknownFormat) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

theorem rejectAll_has_complete_counterexample :
(SourceLineHeaderLogMutants.rejectAll ordinary SourceLineHeaderLogExamples.priorAudit) =
  (⟨ordinary,failed .writerFailure⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(ordinary).occurrence,summarize (failed .writerFailure)⟩]) ∧
SourceLineHeaderLog.perform ordinary SourceLineHeaderLogExamples.priorAudit =
  (⟨ordinary,evaluate ordinary⟩,SourceLineHeaderLogExamples.priorAudit ++ [⟨(ordinary).occurrence,summarize (evaluate ordinary)⟩]) ∧
(SourceLineHeaderLogMutants.rejectAll ordinary SourceLineHeaderLogExamples.priorAudit) ≠ SourceLineHeaderLog.perform ordinary SourceLineHeaderLogExamples.priorAudit ∧
((SourceLineHeaderLogMutants.rejectAll ordinary SourceLineHeaderLogExamples.priorAudit).1.evaluation = failed .writerFailure ∧ (evaluate ordinary).error = none ∧ (evaluate ordinary).output = some ordinaryWire) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · decide
  · exact (by decide)

end SourceLineHeaderLogCounterexamples
