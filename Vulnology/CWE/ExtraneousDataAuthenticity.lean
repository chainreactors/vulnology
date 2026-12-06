import Vulnology.CWE.ExtraneousDataAcceptance
import Vulnology.CWE.DataAuthenticity

namespace CWE.ExtraneousAuthenticity
open DataOrigin

/-- The same extra must reach the reviewed receipt. Here the required origin
check is absent, valid receipts require a trusted supplier, and the corrected
origin check rejects the otherwise unchanged receipt. -/
theorem missing_origin_check {F O R : Type} (trusted : Item F O → Bool) (p : DataProcessing F O)
    (m : DataAuthenticity R) (receipt : Item F O → R)
    (required : ∀ x ∈ p.accompanying, m.verification.Applies (receipt x))
    (missing : ∀ x ∈ p.accompanying, p.admitsAsTrusted x → m.verification.site.check (receipt x) = none)
    (admission : ∀ x ∈ p.accepted, m.accepts (receipt x))
    (validOrigin : ∀ x ∈ p.accompanying, m.valid (receipt x) → trusted x = true)
    (corrected : ∀ x ∈ p.accompanying, trusted x = false → m.rejectedWithAdequateVerification (receipt x))
    (bad : AcceptanceOfExtraneousUntrustedData trusted p) :
    ∃ x ∈ p.accompanying, InsufficientVerificationOfDataAuthenticity m (receipt x) := by
  obtain ⟨_, x, accompanies, grade, used⟩ := bad
  refine ⟨x, accompanies, required _ accompanies, ?_, admission _ used.1, ?_, corrected _ accompanies grade⟩
  · change ¬ Decision.Correct _ _
    rw [missing _ accompanies used]
    exact Decision.absent_not_correct _
  · intro valid
    have h := validOrigin _ accompanies valid
    simp [grade] at h

theorem valid_receipts :
    ∃ (p : DataProcessing Nat Bool) (m : DataAuthenticity Unit),
      AcceptanceOfExtraneousUntrustedData (·.origin) p ∧ ¬ InsufficientVerificationOfDataAuthenticity m () := by
  let extra : Item Nat Bool := ⟨1, false⟩
  refine ⟨⟨[⟨0,true⟩], [extra], [extra], [extra]⟩,
    ⟨⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => True⟩,
      fun _ => True, fun _ => True, fun _ => False⟩, by decide, ?_⟩
  exact DataAuthenticity.valid_receipt trivial

end CWE.ExtraneousAuthenticity
