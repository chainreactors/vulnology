import Vulnology.CWE.MachineFunctionIsolation

namespace VulnologyTests.Proofs.MachineFunctionIsolation

theorem case_1105_all_dependent_uses_isolated : (
open CWE in ∀ {F D M C R : Type} (m : MachineFunctionIsolation F D M C R), ¬ InsufficientEncapsulationOfMachineDependentFunctionality m ↔ ∀ f, m.used f → m.machineDependent f → ¬ m.breached f
) :=
@CWE.machine_isolation_iff

theorem case_1105_distinct_access_routes : (
open CWE in ∃ m : MachineFunctionIsolation Unit Empty Empty Unit Bool, m.used () ∧ m.machineDependent () ∧ m.reaches () () false ∧ m.forbidden () () true ∧ ¬ InsufficientEncapsulationOfMachineDependentFunctionality m
) :=
CWE.distinct_routes_boundary

end VulnologyTests.Proofs.MachineFunctionIsolation
