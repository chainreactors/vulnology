import VulnologyTests.Assert
import VulnologyExamples.ErrorMessageProvenanceExamples

namespace VulnologyTests.Rejections.ErrorMessageProvenanceExamples

-- error-message-provenance-external-own-factory-overclaim
expect_proof_error
example : (
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in (output propagated callRequest).productions = [(.checked 0,externalMessage)]
) :=
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in by rfl

-- error-message-provenance-caught-external-overclaim
expect_proof_error
example : (
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in ExternallyGeneratedSensitiveError (provenanceModel environment (output safe callRequest)) ()
) :=
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in real_external_divide_failure_creates_211

-- error-message-provenance-read-required-overclaim
expect_proof_error
example : (
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in (output verbose).readings = [(0,.obtained 99 1 [10,700])]
) :=
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in by rfl

-- error-message-provenance-hidden-generation-erasure-overclaim
expect_proof_error
example : (
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in (output verbose { publicRequest with publication := none }).productions = []
) :=
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in by rfl

-- error-message-provenance-unknown-origin-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in (output propagated (request (.divide .unknown .one .zero))).failure = none
) :=
open CWE CWE.ErrorMessageProvenanceRuntime CWE.ErrorMessageProvenanceExamples in by rfl

end VulnologyTests.Rejections.ErrorMessageProvenanceExamples
