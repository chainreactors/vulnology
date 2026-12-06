import Vulnology.CWE.DataAuthenticity

namespace VulnologyTests.Proofs.DataAuthenticity

theorem case_345_rejected : (
open CWE in ∀ {R : Type} {m : DataAuthenticity R} {r : R}, ¬ m.accepts r → ¬ InsufficientVerificationOfDataAuthenticity m r
) :=
by apply CWE.DataAuthenticity.rejected_receipt

theorem case_345_uncausal_acceptance : (
open CWE in ∀ {R : Type} {m : DataAuthenticity R} {r : R}, ¬ m.rejectedWithAdequateVerification r → ¬ InsufficientVerificationOfDataAuthenticity m r
) :=
by apply CWE.DataAuthenticity.unrelated_acceptance

theorem case_345_valid_receipt : (
open CWE in ∀ {R : Type} {m : DataAuthenticity R} {r : R}, m.valid r → ¬ InsufficientVerificationOfDataAuthenticity m r
) :=
by apply CWE.DataAuthenticity.valid_receipt

end VulnologyTests.Proofs.DataAuthenticity
