import Vulnology.CWE.LayoutIsolation

namespace VulnologyTests.Proofs.LayoutIsolation

theorem case_188_machine_dependent_function : (
open CWE in ∀ {L F D M C R : Type} {u : LayoutUse L} {m : MachineFunctionIsolation F D M C R} {f client field}, RelianceOnDataMemoryLayout u → (u.reliesOn → m.used f) → m.machineDependent f → (m.details f).mustHide (.representation field) client → (u.reliesOn → (m.details f).exposed (.representation field) client) → InsufficientEncapsulationOfMachineDependentFunctionality m
) :=
@CWE.LayoutUse.isolation

end VulnologyTests.Proofs.LayoutIsolation
