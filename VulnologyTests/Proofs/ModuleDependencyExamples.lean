import VulnologyExamples.ModuleDependencyExamples

namespace VulnologyTests.Proofs.ModuleDependencyExamples

theorem case_1047_circular_module_references : (
CWE.ModulesWithCircularDependencies (CWE.ModuleDependencyManifest.graph CWE.ModuleDependencyExamples.circular)
) :=
CWE.ModuleDependencyExamples.circular_dep

theorem case_1047_explicit_self_reference : (
CWE.ModulesWithCircularDependencies (CWE.ModuleDependencyManifest.graph CWE.ModuleDependencyExamples.selfReference)
) :=
CWE.ModuleDependencyExamples.self_dep

theorem case_1047_one_way_reference_is_not_cycle : (
¬ CWE.ModulesWithCircularDependencies (CWE.ModuleDependencyManifest.graph CWE.ModuleDependencyExamples.ordered)
) :=
CWE.ModuleDependencyExamples.ordered_acyclic

theorem case_1047_zero_edge_path_is_not_cycle : (
¬ CWE.ModulesWithCircularDependencies (CWE.ModuleDependencyManifest.graph CWE.ModuleDependencyExamples.noReferences)
) :=
CWE.ModuleDependencyExamples.empty_paths_are_not_circular

theorem case_1047_undeclared_reference_is_not_complete : (
¬ CWE.ModuleDependencyManifest.Complete CWE.ModuleDependencyExamples.undeclared
) :=
CWE.ModuleDependencyExamples.undeclared_endpoint_rejected

end VulnologyTests.Proofs.ModuleDependencyExamples
