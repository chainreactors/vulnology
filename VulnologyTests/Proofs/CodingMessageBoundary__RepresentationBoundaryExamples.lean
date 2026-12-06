import Vulnology.CWE.CodingMessageBoundary
import VulnologyExamples.RepresentationBoundaryExamples

namespace VulnologyTests.Proofs.CodingMessageBoundary__RepresentationBoundaryExamples

theorem case_172_and_707_grouping_changes_across_the_message_boundary : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding (encoder raw) [7,0,8] ∧ ImproperNeutralization (flow raw) [7,0,8]
) :=
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in by
  refine ⟨raw_is_improper_encoding, CodingTransformation.changedMeaning_violatesMessageContract
    (expected := [[7,0,8]]) (parsed := parse (raw [7,0,8])) raw_is_improper_encoding
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) trivial rfl rfl ?_⟩
  exact fun _ acceptable => acceptable

theorem case_172_regrouped_records_still_meet_the_content_only_contract : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ImproperEncodingOrDecoding (encoder raw) [7,0,8] ∧ ¬ ImproperNeutralization contentFlow [7,0,8]
) :=
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in ⟨raw_is_improper_encoding, regrouping_preserves_content⟩

theorem case_172_intermediate_encoding_was_never_delivered : (
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in let unpublished : MessageFlow (List Nat) (List Symbol) (List (List Nat)) :=
    { flow raw with produced := fun _ _ => False }
  ImproperEncodingOrDecoding (encoder raw) [7,0,8] ∧ ¬ ImproperNeutralization unpublished [7,0,8]
) :=
open CWE CWE.NeutralizationExamples CWE.RepresentationExamples in by
  refine ⟨raw_is_improper_encoding, ?_⟩
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

end VulnologyTests.Proofs.CodingMessageBoundary__RepresentationBoundaryExamples
