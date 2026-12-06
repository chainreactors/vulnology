import Vulnology.CWE.StartupRecoveryRelations

namespace VulnologyTests.Proofs.StartupRecoveryRelations

theorem case_455_design_requires_unchanged : (
open CWE in ∀ {S F A R : Type} {m : StartupFailure S F A} {d : RecoveryDesign S F R} {s e r}, d.toExceptionalConditions = m.toExceptionalConditions → d.specified s e → (m.responded s e (.continued []) → d.selectable s e r ∧ ∀ x, d.selectable s e x → x = r) → d.excludedAlternative s e r → NonExitOnFailedInitializationAt m s e → NotFailingSecurely d s
) :=
@CWE.unchanged_startup_required_by_design

end VulnologyTests.Proofs.StartupRecoveryRelations
