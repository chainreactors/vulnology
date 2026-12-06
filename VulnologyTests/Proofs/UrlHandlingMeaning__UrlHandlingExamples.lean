import Vulnology.CWE.UrlHandlingMeaning
import VulnologyExamples.UrlHandlingExamples

namespace VulnologyTests.Proofs.UrlHandlingMeaning__UrlHandlingExamples

theorem case_177_and_172_completed_decoder_uses_the_other_component_dialect : (
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .formComponent (evaluate (.single .uriComponent))) form ∧ ImproperEncodingOrDecoding (coding .formComponent (.single .uriComponent)) form
) :=
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by
  refine ⟨wrong_form_dialect, wrongHandling_changesDecodedMeaning (bytes := [97,32,98]) wrong_form_dialect (by decide) ?_⟩
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem case_177_rejected_encoded_input_has_no_completed_decoding : (
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .reject)) escaped ∧ ¬ ImproperEncodingOrDecoding (coding .uriComponent .reject) escaped
) :=
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by
  refine ⟨rejecting_everything_is_not_correct, noCompletedDecoding_excludes_codingError ?_⟩
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem case_177_unchanged_encoded_bytes_returned_without_a_decoder : (
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) escaped ∧ ¬ ImproperEncodingOrDecoding (coding .uriComponent .omit) escaped
) :=
open CWE CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by
  refine ⟨omitted_encoded_input, noCompletedDecoding_excludes_codingError ?_⟩
  rintro ⟨_, _, seen, _⟩
  rw [omitted_performs_no_decoding] at seen
  cases seen

end VulnologyTests.Proofs.UrlHandlingMeaning__UrlHandlingExamples
