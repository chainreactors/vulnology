import Vulnology.CWE.RecoveryMenu

namespace VulnologyTests.Proofs.RecoveryMenu

theorem case_636_finite_design_review : (
open CWE in ∀ {R : Type} [DecidableEq R] (d : RecoveryMenu R), d.violated = true ↔ NotFailingSecurely d.model ()
) :=
@CWE.RecoveryMenu.correct

end VulnologyTests.Proofs.RecoveryMenu
