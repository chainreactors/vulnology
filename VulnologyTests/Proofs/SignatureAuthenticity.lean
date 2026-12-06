import Vulnology.CWE.SignatureAuthenticity

namespace VulnologyTests.Proofs.SignatureAuthenticity

theorem case_347_caused_invalid_receipt : (
open CWE in ∀ {R D S C : Type} {s : SignatureVerification R D S C} {r : R} (m : DataAuthenticity R), m.verification.Applies r → (ImproperVerificationOfCryptographicSignature s r → ¬ m.verification.Correct r) → m.accepts r → ¬ m.valid r → m.rejectedWithAdequateVerification r → ImproperVerificationOfCryptographicSignature s r → InsufficientVerificationOfDataAuthenticity m r
) :=
by apply CWE.SignatureVerification.accepted_invalid_signature

theorem case_347_independent_rejection : (
open CWE in ∃ (s : SignatureVerification Unit Unit Unit Unit) (m : DataAuthenticity Unit), ImproperVerificationOfCryptographicSignature s () ∧ m.verification.Applies () ∧ ¬ InsufficientVerificationOfDataAuthenticity m ()
) :=
by apply CWE.SignatureVerification.omitted_signature_on_rejected_record

end VulnologyTests.Proofs.SignatureAuthenticity
