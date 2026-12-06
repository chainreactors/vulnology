import VulnologyExamples.CompilerBufferClearExamples

namespace VulnologyTests.Proofs.CompilerBufferClearExamples

theorem case_14_removed_clear : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in CompilerRemovesBufferClear (model removed approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in removed_clear

theorem case_14_refines_733 : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in CompilerOptimizationChangesProtection (model removed approved).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in refines_parent

theorem case_733_non_buffer_protection : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in CompilerOptimizationChangesProtection changedCheck ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in non_buffer_protection

theorem case_733_requires_compilation : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerOptimizationChangesProtection noCompilation ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in no_compilation

theorem case_733_excludes_manual_edit : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerOptimizationChangesProtection manualEdit ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in manual_edit

theorem case_14_all_incoming_bytes_survive : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ∀ policy, after removed policy = policy.boundary_words
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by intro policy; exact noStores_preserves_all_bytes (by rfl) policy

theorem case_733_retained_clear : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerOptimizationChangesProtection (model retained approved).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_retained_clear : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model retained approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_733_partial_removal : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in CompilerOptimizationChangesProtection (model partiallyRetained approved).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_partial_removal_is_not_untouched : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model partiallyRetained approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_source_must_clear_sensitive_content : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model incomplete approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_read_after_clear : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model readAgain approved) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_733_source_must_have_protection : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerOptimizationChangesProtection (model absent approved).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_public_memory : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model removed {approved with sensitive_values := []}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_733_independent_security_intent : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerOptimizationChangesProtection (model removed {approved with security_critical := false}).toCompilerOptimization ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_scope_mismatch : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model removed {approved with function := "different"}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_source_mismatch : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model removed {approved with source_sha256 := "different"}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_incomplete_incoming_memory : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model removed {approved with boundary_words := [7]}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_preserves_partial_residual : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in after partiallyRetained approved = [0, 0, 7, 7] ∧ before partiallyRetained approved = [0, 0, 0, 0]
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_incomplete_source_residual : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in before incomplete approved = [0, 0, 7, 7]
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

theorem case_14_invalid_byte_policy : (
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in ¬ CompilerRemovesBufferClear (model removed {approved with sensitive_values := [0]}) ()
) :=
open CWE CWE.CompilerBufferClear.Source CWE.CompilerBufferClear.Examples in by decide

end VulnologyTests.Proofs.CompilerBufferClearExamples
