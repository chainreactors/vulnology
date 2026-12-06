import VulnologyExamples.OptimizationComponentExamples

namespace VulnologyTests.Proofs.OptimizationComponentExamples

theorem case_1038_and_435_independent_contracts_pass_integrated_contract_fails : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ImproperInteraction (composition (some rewritten) 2 2).interaction ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in ⟨non_compiler_audit_rewrite, observedLoss⟩

theorem case_1038_composed_effect_has_no_receipt : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ ImproperInteraction (composition none 2 2).interaction ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in ⟨non_compiler_audit_rewrite, noObservedEffect⟩

theorem case_1038_consumer_violates_its_standalone_contract : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ ImproperInteraction (composition (some rewritten) 3 2).interaction ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in ⟨non_compiler_audit_rewrite, consumerAlreadyIncorrect⟩

theorem case_1038_composition_meets_its_own_audit_budget : (
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in InsecureAutomatedOptimization (auditPass [7, 7] true 2) () ∧ ¬ ImproperInteraction (composition (some rewritten) 2 1).interaction ()
) :=
open CWE CWE.AutomatedOptimizationExamples CWE.OptimizationInteraction.Examples in ⟨non_compiler_audit_rewrite, integratedContractSatisfied⟩

end VulnologyTests.Proofs.OptimizationComponentExamples
