import Vulnology.CWE.ExtraneousDataAuthenticity

namespace VulnologyTests.Proofs.ExtraneousDataAuthenticity

theorem case_349_required_origin_check : (
open CWE CWE.DataOrigin in ∀ {F O R : Type} (trusted : Item F O → Bool) (p : DataProcessing F O)
    (m : DataAuthenticity R) (receipt : Item F O → R)
    (_required : ∀ x ∈ p.accompanying, m.verification.Applies (receipt x))
    (_missing : ∀ x ∈ p.accompanying, p.admitsAsTrusted x → m.verification.site.check (receipt x) = none)
    (_admission : ∀ x ∈ p.accepted, m.accepts (receipt x))
    (_validOrigin : ∀ x ∈ p.accompanying, m.valid (receipt x) → trusted x = true)
    (_corrected : ∀ x ∈ p.accompanying, trusted x = false → m.rejectedWithAdequateVerification (receipt x))
    (_bad : AcceptanceOfExtraneousUntrustedData trusted p), ∃ x ∈ p.accompanying, InsufficientVerificationOfDataAuthenticity m (receipt x)
) :=
@CWE.ExtraneousAuthenticity.missing_origin_check

theorem case_349_independently_valid_receipt : (
open CWE CWE.DataOrigin in ∃ (p : DataProcessing Nat Bool) (m : DataAuthenticity Unit),
      AcceptanceOfExtraneousUntrustedData (·.origin) p ∧ ¬ InsufficientVerificationOfDataAuthenticity m ()
) :=
@CWE.ExtraneousAuthenticity.valid_receipts

end VulnologyTests.Proofs.ExtraneousDataAuthenticity
