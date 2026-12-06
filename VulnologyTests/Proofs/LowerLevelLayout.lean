import Vulnology.CWE.LowerLevelLayout

namespace VulnologyTests.Proofs.LowerLevelLayout

theorem case_188_valid_layout : (
open CWE in ∀ {L : Type} {u : LayoutUse L}, u.assumes u.actual → ¬ RelianceOnDataMemoryLayout u
) :=
@CWE.LayoutUse.valid

end VulnologyTests.Proofs.LowerLevelLayout
