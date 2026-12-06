import VulnologyExamples.EncodedInputExamples

namespace VulnologyTests.Proofs.EncodedInputExamples

theorem case_173_refusal_without_conversion : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ImproperHandlingOfAlternateEncoding refused.model () ∧ ¬ ImproperEncodingOrDecoding refused.coding ()
) :=
⟨CWE.EncodedInput.Examples.rejected.1 .alternate,CWE.EncodedInput.Examples.rejected.2⟩

theorem case_175_refusal_without_conversion : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ImproperHandlingOfMixedEncoding refused.model () ∧ ¬ ImproperEncodingOrDecoding refused.coding ()
) :=
⟨CWE.EncodedInput.Examples.rejected.1 .mixed,CWE.EncodedInput.Examples.rejected.2⟩

theorem case_176_refusal_without_conversion : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ImproperHandlingOfUnicodeEncoding refused.model () ∧ ¬ ImproperEncodingOrDecoding refused.coding ()
) :=
⟨CWE.EncodedInput.Examples.rejected.1 .unicode,CWE.EncodedInput.Examples.rejected.2⟩

theorem encoding_outside_destination : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ¬ unsupported.meaning .alternate ∧ unsupported.meaning .mixed ∧ unsupported.meaning .unicode
) :=
CWE.EncodedInput.Examples.out_of_sphere

theorem encoding_single_codec : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ¬ single.meaning .mixed ∧ ¬ single.meaning .unicode ∧ ¬ single.meaning .alternate
) :=
CWE.EncodedInput.Examples.single_scheme

theorem encoding_approved_refusal : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ∀ k, ¬ allowed.meaning k
) :=
CWE.EncodedInput.Examples.expected_rejection

theorem encoding_approved_normalization : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in ∀ k, ¬ variant.meaning k
) :=
CWE.EncodedInput.Examples.normalization

theorem encoding_completed_loss : (
open CWE CWE.EncodedInput CWE.EncodedInput.Examples in (∀ k, changed.meaning k) ∧ ImproperEncodingOrDecoding changed.coding ()
) :=
CWE.EncodedInput.Examples.completed

end VulnologyTests.Proofs.EncodedInputExamples
