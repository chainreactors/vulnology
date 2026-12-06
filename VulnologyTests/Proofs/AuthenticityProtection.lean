import Vulnology.CWE.AuthenticityProtection

namespace VulnologyTests.Proofs.AuthenticityProtection

theorem case_345_protection_aligned : (
open CWE in ∀ {R T C : Type} {m : DataAuthenticity R} {r : R} (p : Protection R T C) (t : T), p.required r t → (∀ c, p.definedFor c t → p.applied c r → p.sufficient c r t → m.accepts r → m.valid r) → InsufficientVerificationOfDataAuthenticity m r → ProtectionMechanismFailure p r t
) :=
by apply CWE.DataAuthenticity.authenticity_defense

theorem case_345_distinct_protection : (
open CWE in ∃ (m : DataAuthenticity Unit) (p : Protection Unit Unit Unit), InsufficientVerificationOfDataAuthenticity m () ∧ p.required () () ∧ ¬ ProtectionMechanismFailure p () ()
) :=
by apply CWE.DataAuthenticity.unrelated_defense

end VulnologyTests.Proofs.AuthenticityProtection
