import Vulnology.CWE.SystemFunctionIsolation

namespace VulnologyTests.Proofs.SystemFunctionIsolation

theorem case_1100_all_platform_sites_standalone : (
open CWE in ∀ {S M : Type} (m : SystemFunctionPlacement S M), ¬ InsufficientIsolationOfSystemDependentFunctions m ↔ ∀ s, m.inProduct s → m.systemDependent s → m.standalone (m.owner s)
) :=
@CWE.system_isolation_iff

end VulnologyTests.Proofs.SystemFunctionIsolation
