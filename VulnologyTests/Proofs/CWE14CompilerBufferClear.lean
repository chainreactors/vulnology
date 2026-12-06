import Vulnology.CWE.CWE14CompilerBufferClear

namespace VulnologyTests.Proofs.CWE14CompilerBufferClear

theorem case_14_to_733_refinement : (
open CWE in ∀ {Build Mechanism : Type} {m : BufferClearOptimization Build Mechanism}
  {build : Build},
  CompilerRemovesBufferClear m build → CompilerOptimizationChangesProtection m.toCompilerOptimization build
) :=
@CWE.compilerBufferClear_implies_733

end VulnologyTests.Proofs.CWE14CompilerBufferClear
