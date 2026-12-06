import Vulnology.CWE.CompilerOptimizationEffects
import VulnologyExamples.CompilerBufferClearExamples
import Vulnology.Theories.DataTransform

namespace CWE.AutomatedOptimizationExamples

open CompilerBufferClear.Source CompilerBufferClear.Examples

/-- A non-compiler code-rewriting pass removes one audit instruction from a
straight-line event program. Required audit cardinality is an independent
input, not inferred from the optimized program. -/
def auditPass (program : List Nat) (automatic : Bool) (required : Nat) :
    AutomatedOptimization Unit Unit (List Nat) Unit where
  uses _ _ := True
  optimizesCodeAutomatically _ := automatic = true
  canProduce _ _ output := output = DataTransform.eraseFirst [7] program
  unintended _ _ output := output ≠ program
  intendedSecurityAssumption _ _ := 0 < required
  mayViolate _ output _ := (program.filter (fun event => event == 7)).length = required ∧
    (output.filter (fun event => event == 7)).length < required

theorem non_compiler_audit_rewrite : InsecureAutomatedOptimization (auditPass [7, 7] true 2) () := by
  refine ⟨(), [7], (), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold auditPass; decide)

theorem manual_rewrite_excluded (program required) :
    ¬ InsecureAutomatedOptimization (auditPass program false required) () := by
  rintro ⟨_, _, _, _, automatic, _⟩
  cases automatic

theorem no_required_security_assumption (program automatic) :
    ¬ InsecureAutomatedOptimization (auditPass program automatic 0) () := by
  rintro ⟨_, _, _, _, _, _, _, intended, _⟩
  exact Nat.lt_irrefl 0 intended

theorem unchanged_code_excluded : ¬ InsecureAutomatedOptimization (auditPass [8] true 1) () := by
  rintro ⟨_, effect, _, _, _, produced, unintended, _⟩
  exact unintended (by simpa [auditPass, DataTransform.eraseFirst] using produced)

theorem removed_buffer_has_unsafe_effect :
    InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed approved) () :=
  CompilerOptimizationEffects.removed_sensitive_clear_implies_1038 removed_clear

end CWE.AutomatedOptimizationExamples
