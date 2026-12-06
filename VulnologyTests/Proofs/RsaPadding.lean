import Vulnology.CWE.RsaPadding

namespace VulnologyTests.Proofs.RsaPadding

theorem case_780_actual_rsa_encoding : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} (use : Use (Method K) P B), UseOfRSAAlgorithmWithoutOAEP use ↔ ∃ k, use.selected = some (.algorithm (.rsaEncryption (.withoutOAEP k)))
) :=
CWE.RSAPadding.exact_use

theorem case_780_known_omission : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} (k : K), UseOfRSAAlgorithmWithoutOAEP (⟨some (.algorithm (.rsaEncryption (.withoutOAEP k))), []⟩ : Use (Method K) P B)
) :=
fun _ => True.intro

theorem case_780_oaep_with_parameters : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} {use : Use (Method K) P B} {k}, use.selected = some (.algorithm (.rsaEncryption (.oaep k))) → ¬ UseOfRSAAlgorithmWithoutOAEP use
) :=
CWE.RSAPadding.encoded

theorem case_780_signature_purpose : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} {use : Use (Method K) P B} {k}, use.selected = some (.algorithm (.signature k)) → ¬ UseOfRSAAlgorithmWithoutOAEP use
) :=
CWE.RSAPadding.signature

theorem case_780_unexecuted : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} {use : Use (Method K) P B} , use.selected = none → ¬ UseOfRSAAlgorithmWithoutOAEP use
) :=
CWE.RSAPadding.not_executed

theorem case_780_to_327 : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} {use : Use (Method K) P B} {reviews : List (Review (Method K) P B)}, UseOfRSAAlgorithmWithoutOAEP use → (∀ k, use.selected = some (.algorithm (.rsaEncryption (.withoutOAEP k))) → ∃ b ∈ use.applicable, Adverse reviews (.algorithm (.rsaEncryption (.withoutOAEP k))) b) → UseOfBrokenOrRiskyCryptographicAlgorithm use reviews
) :=
CWE.RSAPadding.to_327

theorem case_780_other_reviewed_risk : (
open CWE CWE.RSAPadding CWE.CryptographicMethod in ∀ {K P B : Type} {use : Use (Method K) P B} {reviews : List (Review (Method K) P B)} {k b}, use.selected = some (.algorithm (.signature k)) → b ∈ use.applicable → Adverse reviews (.algorithm (.signature k)) b → UseOfBrokenOrRiskyCryptographicAlgorithm use reviews ∧ ¬ UseOfRSAAlgorithmWithoutOAEP use
) :=
CWE.RSAPadding.signature_review

end VulnologyTests.Proofs.RsaPadding
