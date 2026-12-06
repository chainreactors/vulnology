import VulnologyExamples.RepresentationBoundaryExamples

namespace VulnologyTests.Proofs.RepresentationBoundaryExamples

theorem representation_lost_meaning : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in NonEquivalentTransformation (rendering raw) [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_loses_original_meaning

theorem representation_introduced_meaning : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in NonEquivalentTransformation (rendering raw) [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_introduces_control_meaning

theorem representation_encoding_error : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding (encoder raw) [7, 0, 8]
) :=
CWE.RepresentationExamples.raw_is_improper_encoding

theorem representation_quoted_meanings : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ∀ input, (rendering quoted).Equivalent input
) :=
CWE.RepresentationExamples.quoted_preserves_all_meanings

theorem representation_quoted_all_inputs : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ∀ input, ¬ NonEquivalentTransformation (rendering quoted) input
) :=
CWE.RepresentationExamples.quoted_all_inputs_equivalent

theorem representation_proper_encoding : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ∀ input, ¬ ImproperEncodingOrDecoding (encoder quoted) input
) :=
CWE.RepresentationExamples.quoted_all_inputs_proper_encoding

theorem representation_unperformed : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ¬ NonEquivalentTransformation noConversion [7, 0, 8]
) :=
CWE.RepresentationExamples.unperformed_change_is_not_a_defect

theorem representation_decoding_error : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding flattenedDecoder [.literal 7, .separator, .literal 8]
) :=
CWE.RepresentationExamples.decoding_loses_structure

theorem representation_structured_decoding : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ∀ input, ¬ ImproperEncodingOrDecoding structuredDecoder input
) :=
CWE.RepresentationExamples.structured_decoding_preserves_all_inputs

theorem representation_elements_not_structure : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in (parse [.literal 7, .separator, .literal 8]).flatten = [7, 8] ∧ parse [.literal 7, .separator, .literal 8] ≠ [[7, 8]]
) :=
CWE.RepresentationExamples.decoding_preserves_elements_but_not_meaning

end VulnologyTests.Proofs.RepresentationBoundaryExamples
