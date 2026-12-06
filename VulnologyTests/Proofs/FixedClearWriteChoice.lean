import Vulnology.CWE.FixedClearWriteChoice

namespace VulnologyTests.Proofs.FixedClearWriteChoice

theorem case_123_fixed_interval_excluded : (
open CWE CWE.WriteChoice in ∀ e : FixedClear.Evidence, ¬ WriteWhatWhereCondition e.model () ()
) :=
CWE.WriteChoice.FixedClear.Evidence.excludes

theorem case_123_wider_domain : (
open CWE CWE.WriteChoice in ∀ {S A C D V : Type} (e : FixedClear.Evidence) {m : WriteChoice S A C D V} {s a} (d : D) (v : V), (m.CanStore s a d v → e.model.CanStore () () e.position e.excluded) → ¬ WriteWhatWhereCondition m s a
) :=
CWE.WriteChoice.FixedClear.excludes_wider

end VulnologyTests.Proofs.FixedClearWriteChoice
