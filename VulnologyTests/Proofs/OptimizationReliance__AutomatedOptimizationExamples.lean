import Vulnology.CWE.OptimizationReliance
import VulnologyExamples.AutomatedOptimizationExamples

namespace VulnologyTests.Proofs.OptimizationReliance__AutomatedOptimizationExamples

theorem case_1038_and_758_successful_invocation_relies_on_unguaranteed_audit_count : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ RelianceOnUnguaranteedBehavior (auditConsumer 2 (some [7,7]) true (fun _ => True)) ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in by
  refine ⟨non_compiler_audit_rewrite, ?_⟩
  refine ⟨trivial, (), (), (), [7,7], (), rfl, rfl, ?_⟩
  intro guaranteed
  have wrong := guaranteed [7] trivial
  contradiction

theorem case_1038_optimization_defect_violates_a_guaranteed_audit_count : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ RelianceOnUnguaranteedBehavior (auditConsumer 2 (some [7,7]) true (fun output => (output.filter (fun event => event == 7)).length = 2)) ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in by
  refine ⟨non_compiler_audit_rewrite, guaranteedActualReliance_excludes_758 ?_⟩
  intro _ _ _ _ _ _ _ output allowed
  exact allowed

theorem case_1038_planned_pass_without_archived_consumer_use : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ RelianceOnUnguaranteedBehavior (auditConsumer 2 none true (fun _ => True)) ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in by
  refine ⟨non_compiler_audit_rewrite, ?_⟩
  rintro ⟨_, _, _, _, _, _, used, _⟩
  cases used

theorem case_1038_consumer_does_not_rely_on_the_audit_count : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ RelianceOnUnguaranteedBehavior (auditConsumer 2 (some [7,7]) false (fun _ => True)) ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationReliance in by
  refine ⟨non_compiler_audit_rewrite, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, relied, _⟩
  cases relied

end VulnologyTests.Proofs.OptimizationReliance__AutomatedOptimizationExamples
