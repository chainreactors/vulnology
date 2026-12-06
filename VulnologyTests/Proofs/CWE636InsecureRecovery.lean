import Vulnology.CWE.CWE636InsecureRecovery

namespace VulnologyTests.Proofs.CWE636InsecureRecovery

theorem case_636_mandated_choice : (
open CWE in ∀ {S F R : Type} {m : RecoveryDesign S F R} {s e r}, m.inScope s → m.reached s → m.holds s e → m.specified s e → m.selectable s e r → (∀ x, m.selectable s e x → x = r) → (NotFailingSecurelyAt m s e ↔ m.excludedAlternative s e r)
) :=
@CWE.single_required_recovery

end VulnologyTests.Proofs.CWE636InsecureRecovery
