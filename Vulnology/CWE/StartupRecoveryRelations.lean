import Vulnology.CWE.CWE455FailedStartup
import Vulnology.CWE.CWE636InsecureRecovery

namespace CWE

theorem unchanged_startup_required_by_design
    {m : StartupFailure S F A} {d : RecoveryDesign S F R} {s e r}
    (same : d.toExceptionalConditions = m.toExceptionalConditions)
    (specified : d.specified s e)
    (required : m.responded s e (.continued []) →
      d.selectable s e r ∧ ∀ x, d.selectable s e x → x = r)
    (safer : d.excludedAlternative s e r) (bad : NonExitOnFailedInitializationAt m s e) :
    NotFailingSecurely d s := by
  obtain ⟨scope, reached, _, occurred, _, unchanged⟩ := bad
  obtain ⟨choice, only⟩ := required unchanged
  exact ⟨e, (single_required_recovery (same ▸ scope) (same ▸ reached) (same ▸ occurred)
    specified choice only).mpr safer⟩

end CWE
