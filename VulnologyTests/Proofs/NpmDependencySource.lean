import Vulnology.CWE.NpmDependencySource

namespace VulnologyTests.Proofs.NpmDependencySource

theorem case_1395_introduced_and_fixed : (
open CWE CWE.VulnerableDependency in Npm.inInterval ⟨7,0,0⟩ ⟨7,0,5⟩ ⟨7,0,0⟩ = true ∧ Npm.inInterval ⟨7,0,0⟩ ⟨7,0,5⟩ ⟨7,0,5⟩ = false
) :=
CWE.VulnerableDependency.Npm.interval_boundaries

end VulnologyTests.Proofs.NpmDependencySource
