import Vulnology.CWE.EncodedInputCoding

namespace VulnologyTests.Proofs.EncodedInputCoding

theorem case_173_to_172 : (
open CWE CWE.EncodedInput in ∀ {e : Observation} {text : String}, ImproperHandlingOfAlternateEncoding e.model () → e.requirement = .deliver → e.actual = some text → ImproperEncodingOrDecoding e.coding ()
) :=
by intro e text bad deliver returned; exact CWE.EncodedInput.to_172 (kind := .alternate) bad deliver returned

theorem case_175_to_172 : (
open CWE CWE.EncodedInput in ∀ {e : Observation} {text : String}, ImproperHandlingOfMixedEncoding e.model () → e.requirement = .deliver → e.actual = some text → ImproperEncodingOrDecoding e.coding ()
) :=
by intro e text bad deliver returned; exact CWE.EncodedInput.to_172 (kind := .mixed) bad deliver returned

theorem case_176_to_172 : (
open CWE CWE.EncodedInput in ∀ {e : Observation} {text : String}, ImproperHandlingOfUnicodeEncoding e.model () → e.requirement = .deliver → e.actual = some text → ImproperEncodingOrDecoding e.coding ()
) :=
by intro e text bad deliver returned; exact CWE.EncodedInput.to_172 (kind := .unicode) bad deliver returned

end VulnologyTests.Proofs.EncodedInputCoding
