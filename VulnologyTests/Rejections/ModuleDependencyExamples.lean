import VulnologyTests.Assert
import VulnologyExamples.ModuleDependencyExamples

namespace VulnologyTests.Rejections.ModuleDependencyExamples

-- 1047-reject-cycle-from-one-way-reference
expect_proof_error
example : (
CWE.ModulesWithCircularDependencies (CWE.ModuleDependencyManifest.graph CWE.ModuleDependencyExamples.ordered)
) :=
CWE.ModuleDependencyExamples.circular_dep

end VulnologyTests.Rejections.ModuleDependencyExamples
