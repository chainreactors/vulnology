import Vulnology.CWE.EarlyAmplification

namespace VulnologyTests.Proofs.EarlyAmplification

theorem case_408_prior_applicable_clearance : (
open CWE in ∀ {I T : Type} {m : OperationAdmission I T}, (∀ i t, m.performed i t → m.legitimate i → m.expensive i t → m.clearedBefore i t) → ¬ EarlyAmplification m
) :=
@CWE.OperationAdmission.guarded

end VulnologyTests.Proofs.EarlyAmplification
