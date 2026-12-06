import Vulnology.CWE.CryptographicMethod

namespace CWE.RSAPadding

/-- Knowledge of an encoding is explicit. An unobserved encoding is an
inspection error; it is never interpreted as a known omission of OAEP. -/
inductive Encoding (Parameters : Type) where
  | oaep (configuration : Parameters)
  | withoutOAEP (configuration : Parameters)
  deriving DecidableEq

inductive Method (Parameters : Type) where
  | rsaEncryption (encoding : Encoding Parameters)
  | signature (configuration : Parameters)
  | other (configuration : Parameters)
  deriving DecidableEq

end CWE.RSAPadding

namespace CWE
open RSAPadding CryptographicMethod

/-- CWE-780 applies to an actually used RSA encryption scheme, including
RSA encryption for key transport. Signature encodings have a different purpose. -/
def UseOfRSAAlgorithmWithoutOAEP (use : Use (Method K) P B) : Prop :=
  match use.selected with
  | some (.algorithm (.rsaEncryption (.withoutOAEP _))) => True
  | _ => False

instance (use : Use (Method K) P B) : Decidable (UseOfRSAAlgorithmWithoutOAEP use) := by
  unfold UseOfRSAAlgorithmWithoutOAEP; split <;> infer_instance

namespace RSAPadding

theorem exact_use (use : Use (Method K) P B) : UseOfRSAAlgorithmWithoutOAEP use ↔
    ∃ configuration, use.selected = some (.algorithm (.rsaEncryption (.withoutOAEP configuration))) := by
  cases h : use.selected with
  | none => simp [UseOfRSAAlgorithmWithoutOAEP, h]
  | some subject =>
    cases subject with
    | protocol p => simp [UseOfRSAAlgorithmWithoutOAEP, h]
    | algorithm method =>
      cases method with
      | signature k => simp [UseOfRSAAlgorithmWithoutOAEP, h]
      | other k => simp [UseOfRSAAlgorithmWithoutOAEP, h]
      | rsaEncryption encoding => cases encoding <;> simp [UseOfRSAAlgorithmWithoutOAEP, h]

theorem encoded {use : Use (Method K) P B} {k}
    (actual : use.selected = some (.algorithm (.rsaEncryption (.oaep k)))) :
    ¬ UseOfRSAAlgorithmWithoutOAEP use := by simp [UseOfRSAAlgorithmWithoutOAEP, actual]

theorem signature {use : Use (Method K) P B} {k}
    (actual : use.selected = some (.algorithm (.signature k))) :
    ¬ UseOfRSAAlgorithmWithoutOAEP use := by simp [UseOfRSAAlgorithmWithoutOAEP, actual]

theorem not_executed {use : Use (Method K) P B} (actual : use.selected = none) :
    ¬ UseOfRSAAlgorithmWithoutOAEP use := by simp [UseOfRSAAlgorithmWithoutOAEP, actual]

theorem to_327 {use : Use (Method K) P B} {reviews : List (Review (Method K) P B)}
    (finding : UseOfRSAAlgorithmWithoutOAEP use)
    (reviewed : ∀ k, use.selected = some (.algorithm (.rsaEncryption (.withoutOAEP k))) →
      ∃ b ∈ use.applicable, Adverse reviews (.algorithm (.rsaEncryption (.withoutOAEP k))) b) :
    UseOfBrokenOrRiskyCryptographicAlgorithm use reviews := by
  obtain ⟨k, selected⟩ := (exact_use use).mp finding
  obtain ⟨basis, applies, risk⟩ := reviewed k selected
  exact of_review selected applies risk

/-- An independent concern about a different cryptographic operation can
establish the parent without supplying an RSA encryption omission. -/
theorem signature_review {use : Use (Method K) P B} {reviews : List (Review (Method K) P B)} {k basis}
    (used : use.selected = some (.algorithm (.signature k))) (applies : basis ∈ use.applicable)
    (risk : Adverse reviews (.algorithm (.signature k)) basis) :
    UseOfBrokenOrRiskyCryptographicAlgorithm use reviews ∧ ¬ UseOfRSAAlgorithmWithoutOAEP use :=
  ⟨of_review used applies risk, signature used⟩

end RSAPadding
end CWE
