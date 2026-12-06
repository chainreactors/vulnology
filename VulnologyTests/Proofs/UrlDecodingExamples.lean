import VulnologyExamples.UrlDecodingExamples

namespace VulnologyTests.Proofs.UrlDecodingExamples

theorem url_decoding_once_actual : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run once (some sources) = ⟨[event0], none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.once_actual

theorem url_decoding_twice_actual : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run twice (some sources) = ⟨[event0,event1], none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.twice_actual

theorem url_decoding_original_twice_actual : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run originalTwice (some sources) = ⟨[event0,eventOriginal1], none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.original_twice_actual

theorem url_decoding_nested_actual : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run nested (some sources) = ⟨[event0,eventNested1], none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.nested_actual

theorem url_decoding_fields_actual : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run fields (some sources) = ⟨[event0,eventField1], none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.fields_actual

theorem url_decoding_derived_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in DoubleDecodingOfSameData (model (run twice (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.derived_double

theorem url_decoding_original_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in DoubleDecodingOfSameData (model (run originalTwice (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.original_double

theorem url_decoding_unchanged_output_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in event0.output = eventOriginal1.output ∧ DoubleDecodingOfSameData (model (run originalTwice (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.original_double_does_not_require_changed_output

theorem url_decoding_once_no_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ origin, ¬DoubleDecodingOfSameData (model (run once (some sources))) origin
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.once_no_double

theorem url_decoding_nested_no_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ origin, ¬DoubleDecodingOfSameData (model (run nested (some sources))) origin
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.nested_no_double

theorem url_decoding_separate_fields_no_double : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ origin, ¬DoubleDecodingOfSameData (model (run fields (some sources))) origin
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.separate_fields_no_double

theorem url_decoding_identical_bytes_independent_origin : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in sources[0]?.map Source.bytes = sources[1]?.map Source.bytes ∧ sources[0]?.map Source.origin ≠ sources[1]?.map Source.origin
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.identical_bytes_are_not_origin_identity

theorem url_decoding_empty_is_not_unknown : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [] (some []) = ⟨[], none⟩ ∧ run [] none = ⟨[],some (0,.unknownSources)⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.empty_known_is_not_unknown

theorem url_decoding_invalid_reference_prefix : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [first,⟨.decoded 2,0,some .uriComponent⟩,second] (some sources) = ⟨[event0],some (1,.missingDecoded 2)⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.invalid_reference_retains_prefix

theorem url_decoding_unknown_dialect_prefix : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [first,⟨.decoded 0,0,none⟩,second] (some sources) = ⟨[event0],some (1,.codec .unknownDialect)⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.unknown_dialect_retains_prefix

theorem url_decoding_missing_original_explicit : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [⟨.original 4,0,some .uriComponent⟩] (some sources) = ⟨[],some (0,.missingOriginal 4)⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.missing_original_is_explicit

theorem url_decoding_codec_error_stops : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [first,second] (some [⟨7,[37,71,48]⟩]) = ⟨[],some (0,.codec (.invalidHex 1))⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.codec_error_stops_before_later_commands

theorem url_decoding_failed_calls_not_decoding : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ¬DoubleDecodingOfSameData (model (run [first,second] (some [⟨7,[37,71,48]⟩]))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.no_transformation_from_failed_calls

theorem url_decoding_error_audit_history : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ history : List Audit, (execute (run [⟨.original 4,0,some .uriComponent⟩]) 91 (some sources) history).2 = history ++ [⟨91,⟨0,some (0,.missingOriginal 4)⟩⟩]
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.prior_audit_and_error_remain

theorem url_decoding_actual_derived_source : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in event1.source = .decoded 0 ∧ event1.input = event0.output ∧ event1.origin = event0.origin
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in CWE.UrlDecodingExamples.report_free_actual_sources

theorem url_decoding_all_program_events_sound : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ program sources, Valid (run program sources)
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run_valid

theorem url_decoding_halted_step_preserved : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ sources command execution, execution.failure ≠ none → step sources command execution = execution
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in @halted_step_preserves_everything

theorem url_decoding_legal_step_available : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ∀ sources command execution source dialect output, execution.failure = none → resolve sources execution.events command.source = .known source → command.dialect = some dialect → decode dialect source.bytes = .ok output → step sources command execution = ⟨execution.events ++ [⟨execution.events.length,command.source,source.origin,command.layer,dialect,source.bytes,output⟩],none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in @legal_step_available

end VulnologyTests.Proofs.UrlDecodingExamples
