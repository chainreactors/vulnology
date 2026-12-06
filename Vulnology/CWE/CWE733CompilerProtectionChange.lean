import Vulnology.CWE.CompilerOptimizationModel

namespace CWE

/-- CWE-733 does not require an observed disclosure or exploit. A compiler
optimization actually removes or changes an implemented security protection. -/
def CompilerOptimizationChangesProtection
    (m : CompilerOptimization Build Mechanism) (build : Build) : Prop :=
  ∃ mechanism, m.changedProtection build mechanism

end CWE
