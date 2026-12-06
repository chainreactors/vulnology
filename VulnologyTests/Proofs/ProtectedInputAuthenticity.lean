import Vulnology.CWE.ProtectedInputAuthenticity

namespace VulnologyTests.Proofs.ProtectedInputAuthenticity

theorem case_649_to_345 : (
open CWE CWE.ProtectedInput in ∀ {C R : Type} {u : Use C} {m : DataAuthenticity R} {r : R}, RelianceOnConcealedInputWithoutIntegrity u → m.verification.Applies r → ((¬ ∃ c ∈ u.controls, u.detectsModification c) → m.verification.site.check r = none) → m.accepts r → ¬ m.valid r → m.rejectedWithAdequateVerification r → InsufficientVerificationOfDataAuthenticity m r
) :=
@CWE.ProtectedInput.to_authenticity

theorem case_649_valid_receipt : (
open CWE CWE.ProtectedInput in RelianceOnConcealedInputWithoutIntegrity Examples.concealed ∧ ¬ InsufficientVerificationOfDataAuthenticity Examples.genuine ()
) :=
CWE.ProtectedInput.Examples.genuine_receipt

end VulnologyTests.Proofs.ProtectedInputAuthenticity
