import VulnologyExamples.AutomatedOptimizationExamples

namespace VulnologyTests.Proofs.AutomatedOptimizationExamples

theorem case_1038_non_compiler_audit_rewrite : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in InsecureAutomatedOptimization (auditPass [7, 7] true 2) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in non_compiler_audit_rewrite

theorem case_1038_manual_rewrite_excluded : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ∀ program required, ¬ InsecureAutomatedOptimization (auditPass program false required) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in manual_rewrite_excluded

theorem case_1038_independent_assumption_required : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ∀ program automatic, ¬ InsecureAutomatedOptimization (auditPass program automatic 0) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in no_required_security_assumption

theorem case_1038_unchanged_code_excluded : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (auditPass [8] true 1) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in unchanged_code_excluded

theorem case_1038_removed_sensitive_clear : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in removed_buffer_has_unsafe_effect

theorem case_1038_all_bound_buffer_removals : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ∀ input policy, CompilerRemovesBufferClear (CWE.CompilerBufferClear.Source.model input policy) () → InsecureAutomatedOptimization (CompilerOptimizationEffects.model input policy) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by intro input policy weakness; exact CompilerOptimizationEffects.removed_sensitive_clear_implies_1038 weakness

theorem case_1038_retained_clear_excluded : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model retained approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_partial_removal_restores_sensitive_byte : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in InsecureAutomatedOptimization (CompilerOptimizationEffects.model partiallyRetained approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_incomplete_source_can_still_lose_protection : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in InsecureAutomatedOptimization (CompilerOptimizationEffects.model incomplete approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_read_retains_clearing : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model readAgain approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_absent_clearing_is_not_an_optimization_effect : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model absent approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_public_byte_change_is_not_security_violation : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed {approved with sensitive_values := []}) () ∧ CompilerOptimizationChangesProtection (CWE.CompilerBufferClear.Source.model removed {approved with sensitive_values := []}).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_already_cleared_memory_has_no_observed_effect : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed {approved with boundary_words := [0, 0, 0, 0]}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_source_scope_required : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed {approved with source_sha256 := "other"}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_security_intent_required : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed {approved with security_critical := false}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_increased_clearing_does_not_borrow_existing_residual : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model {incomplete with target_clear_count := 4} approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_counts_must_stay_in_selected_memory : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ InsecureAutomatedOptimization (CompilerOptimizationEffects.model {removed with target_clear_count := 8} approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_effect_pairs_preserve_the_same_position : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in CompilerOptimizationEffects.observed partiallyRetained approved = [(0, 0), (0, 0), (0, 7), (0, 7)]
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by decide

theorem case_1038_forged_effect_is_not_produced : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ¬ (CompilerOptimizationEffects.model retained approved).canProduce () () [(0, 7)]
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in by change ¬ ([(0, 7)] = CompilerOptimizationEffects.observed retained approved); decide

theorem case_733_and_1038_actual_optimized_footprint_restores_protected_data : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in CompilerOptimizationChangesProtection (CWE.CompilerBufferClear.Source.model removed approved).toCompilerOptimization () ∧
  InsecureAutomatedOptimization (CompilerOptimizationEffects.model removed approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples CWE.AutomatedOptimizationExamples in ⟨refines_parent, removed_buffer_has_unsafe_effect⟩

end VulnologyTests.Proofs.AutomatedOptimizationExamples
