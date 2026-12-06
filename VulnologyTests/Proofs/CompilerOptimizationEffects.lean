import Vulnology.CWE.CompilerOptimizationEffects

namespace VulnologyTests.Proofs.CompilerOptimizationEffects

theorem case_733_to_1038_changed_protection_restores_a_policy_sensitive_word : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerOptimizationEffects in ∀ i p, CompilerOptimizationChangesProtection (CWE.CompilerBufferClear.Source.model i p).toCompilerOptimization () →
  restoresSensitive p (observed i p) → InsecureAutomatedOptimization (CWE.CompilerOptimizationEffects.model i p) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerOptimizationEffects in fun _ _ => changedProtection_with_restoredSensitive

end VulnologyTests.Proofs.CompilerOptimizationEffects
