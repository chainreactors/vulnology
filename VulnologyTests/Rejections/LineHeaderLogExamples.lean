import VulnologyTests.Assert
import VulnologyExamples.LineHeaderLogExamples

namespace VulnologyTests.Rejections.LineHeaderLogExamples

-- line-output-lf-is-not-crlf-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperCRLFNeutralization crlf lfRecord
) :=
by exact CWE.LineHeaderLogExamples.lf_environment_is_not_http

-- line-output-display-is-header-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http displayOnly
) :=
by exact CWE.LineHeaderLogExamples.request_header_is_covered

-- line-output-construct-is-write-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperLogNeutralization logging constructOnly
) :=
by exact CWE.LineHeaderLogExamples.external_crlf_is_written_without_any_reader

-- line-output-internal-borrows-external-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperLogNeutralization logging internalLog
) :=
by exact CWE.LineHeaderLogExamples.external_crlf_is_written_without_any_reader

-- line-output-ordinary-ows-is-injection-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperHTTPHeaderNeutralization http interiorOWS
) :=
by exact CWE.LineHeaderLogExamples.leading_space_uses_the_same_continuation_grammar

-- line-output-template-borrows-source-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in sourceSpan continuationWire ⟨.line,0,2⟩ = some (0,2)
) :=
by rfl

-- line-output-percent-implicit-decode-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in (evaluate encodedButRaw).output = some encodedHeaderWire
) :=
by rfl

-- line-output-unknown-codec-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in evaluate unknownCodec = evaluate encodedHeader
) :=
by rfl

-- line-output-fail-before-has-write-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperLogNeutralization logging failBefore
) :=
by exact CWE.LineHeaderLogExamples.failed_after_commit_preserves_actual_log_effect.2.2

-- line-output-fail-after-erases-write-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ¬ ImproperLogNeutralization logging failAfter
) :=
by exact CWE.LineHeaderLogExamples.failed_before_commit_creates_no_log_write.2.2

-- line-output-semicolon-is-crlf-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization crlf semicolonLog
) :=
by exact CWE.LineHeaderLogExamples.crlf_input_is_unneutralized

-- line-output-literal-lf-borrows-control-overclaim
expect_proof_error
example : (
open CWE CWE.LineHeaderLogProtocol CWE.LineHeaderLogExamples in ImproperCRLFNeutralization crlf mixedLog
) :=
by exact CWE.LineHeaderLogExamples.crlf_input_is_unneutralized

end VulnologyTests.Rejections.LineHeaderLogExamples
