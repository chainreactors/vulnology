import Vulnology.CWE.CWE636InsecureRecovery
import Vulnology.Mod.ExceptionalHandling

namespace CWE

theorem design_failure_with_observed_response {d : RecoveryDesign S F R}
    {handling : ExceptionalConditionHandling S F R} {s e r}
    (same : handling.toExceptionalConditions = d.toExceptionalConditions)
    (unusual : d.unusual s e) (choice : d.selectable s e r)
    (occurred : handling.responded s e (some r))
    (contract : d.excludedAlternative s e r → ¬ handling.intended s e (some r))
    (bad : NotFailingSecurelyAt d s e) : ImproperExceptionalConditionHandling handling s := by
  obtain ⟨scope, reached, held, _, _, inferior⟩ := bad
  exact ⟨same ▸ scope, same ▸ reached, e, some r, same ▸ unusual, same ▸ held,
    occurred, contract (inferior r choice)⟩

end CWE
