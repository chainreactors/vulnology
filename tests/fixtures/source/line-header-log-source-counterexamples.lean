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
