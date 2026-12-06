import Vulnology.CWE.CWE1220AccessGranularity

namespace VulnologyTests.Proofs.CWE1220AccessGranularity

theorem case_1220_layout_separation : (
open CWE in ∀ {R L C : Type} (m : AccessGranularity R L C) (d : AccessDistinction R) (layout : L), (∃ enabled, d.RealizedBy (m.permits ⟨layout, enabled⟩)) ↔ ∀ r, d.grant r → ∃ unit, m.covers layout unit r ∧ ∀ t, d.restrict t → ¬ m.covers layout unit t
) :=
@CWE.layout_separates_iff

end VulnologyTests.Proofs.CWE1220AccessGranularity
