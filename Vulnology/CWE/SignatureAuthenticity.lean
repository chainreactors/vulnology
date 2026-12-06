import Vulnology.CWE.CryptographicSignature
import Vulnology.CWE.DataAuthenticity

namespace CWE.SignatureVerification

theorem accepted_invalid_signature {s : SignatureVerification R D S C} {r : R}
    (m : DataAuthenticity R) (applies : m.verification.Applies r)
    (signatureDeterminesCheck : ImproperVerificationOfCryptographicSignature s r → ¬ m.verification.Correct r)
    (accepted : m.accepts r) (invalid : ¬ m.valid r) (wouldReject : m.rejectedWithAdequateVerification r)
    (bad : ImproperVerificationOfCryptographicSignature s r) : InsufficientVerificationOfDataAuthenticity m r :=
  ⟨applies, signatureDeterminesCheck bad, accepted, invalid, wouldReject⟩

theorem omitted_signature_on_rejected_record :
    ∃ (s : SignatureVerification Unit Unit Unit Unit) (m : DataAuthenticity Unit),
      ImproperVerificationOfCryptographicSignature s () ∧ m.verification.Applies () ∧
      ¬ InsufficientVerificationOfDataAuthenticity m () := by
  let s : SignatureVerification Unit Unit Unit Unit := ⟨fun _ => True, fun _ _ _ => True,
    fun _ _ _ actual => actual = none, fun _ _ _ _ => False⟩
  let v : InputValidation Unit := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => False⟩
  let m : DataAuthenticity Unit := ⟨v, fun _ => False, fun _ => False, fun _ => True⟩
  exact ⟨s, m, omitted (m := s) (d := ()) (s := ()) trivial trivial rfl,
    ⟨trivial, trivial, trivial⟩, DataAuthenticity.rejected_receipt (m := m) id⟩

end CWE.SignatureVerification
