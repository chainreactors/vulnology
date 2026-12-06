import Vulnology.CWE.CWE733CompilerProtectionChange

namespace CWE

def CompilerRemovesBufferClear
    (m : BufferClearOptimization Build Mechanism) (build : Build) : Prop :=
  ∃ mechanism, m.toCompilerOptimization.changedProtection build mechanism ∧
    m.sourceClearsSensitive build mechanism ∧ m.unreadAfterClear build mechanism ∧
    m.targetLeavesUntouched build mechanism

theorem compilerBufferClear_implies_733
    {m : BufferClearOptimization Build Mechanism} {build : Build}
    (weakness : CompilerRemovesBufferClear m build) :
    CompilerOptimizationChangesProtection m.toCompilerOptimization build := by
  obtain ⟨mechanism, changed, _⟩ := weakness
  exact ⟨mechanism, changed⟩

end CWE
