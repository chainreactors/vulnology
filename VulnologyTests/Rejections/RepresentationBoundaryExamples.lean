import VulnologyTests.Assert
import VulnologyExamples.RepresentationBoundaryExamples

namespace VulnologyTests.Rejections.RepresentationBoundaryExamples

-- representation-quoted-error-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in NonEquivalentTransformation (rendering quoted) [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_loses_original_meaning

-- representation-proper-encoding-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding (encoder quoted) [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_is_improper_encoding

-- representation-unperformed-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in NonEquivalentTransformation noConversion [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_loses_original_meaning

-- representation-structured-error-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding structuredDecoder [.literal 7, .separator, .literal 8]
) :=
CWE.RepresentationExamples.decoding_loses_structure

end VulnologyTests.Rejections.RepresentationBoundaryExamples
