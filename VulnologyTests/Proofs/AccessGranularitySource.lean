import Vulnology.CWE.AccessGranularitySource

namespace VulnologyTests.Proofs.AccessGranularitySource

theorem case_1220_singleton_table_exact : (
open CWE CWE.GranularitySource in ∀ e : Evidence, (∃ s, (AccessDistinction.pair e.sample.grant e.sample.restrict).RealizedBy (e.model.permits s)) ↔ ∃ row, decision e.fields [row] e.sample.grant = true ∧ decision e.fields [row] e.sample.restrict = false
) :=
@CWE.GranularitySource.Evidence.singleton_table_exact

end VulnologyTests.Proofs.AccessGranularitySource
