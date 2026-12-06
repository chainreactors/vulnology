import VulnologyExamples.ModuleDependencyExamples
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.ModuleDependencyExamples__CWE1120QuantitativeComplexity

theorem case_1047_reference_count_alone_does_not_prove_cycle : (
open CWE CWE.ModuleDependencyManifest CWE.ModuleDependencyExamples in ExcessiveCodeComplexity (fun x : Manifest Bool => Except.ok (ε := Empty) x.references.length) (fun actual limit => limit < actual) ordered 0 ∧ ¬ ModulesWithCircularDependencies (graph ordered)
) :=
open CWE CWE.ModuleDependencyExamples in ⟨⟨1, rfl, by decide⟩, ordered_acyclic⟩

end VulnologyTests.Proofs.ModuleDependencyExamples__CWE1120QuantitativeComplexity
