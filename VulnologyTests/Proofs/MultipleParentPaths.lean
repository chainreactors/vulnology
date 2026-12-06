import Vulnology.CWE.MultipleParentPaths

namespace VulnologyTests.Proofs.MultipleParentPaths

theorem multiple_parent_slash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalSlashTraversal (inputs false) "dir/../../secret"
) :=
CWE.MultipleParentExamples.slash_multiple_escape

theorem multiple_parent_backslash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalBackslashTraversal (inputs true) "dir\\..\\..\\secret"
) :=
CWE.MultipleParentExamples.backslash_multiple_escape

theorem multiple_parent_start_only_slash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalSlashTraversal (startOnly false) "dir/../../secret"
) :=
CWE.MultipleParentExamples.start_only_misses_slash

theorem multiple_parent_start_only_backslash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalBackslashTraversal (startOnly true) "dir\\..\\..\\secret"
) :=
CWE.MultipleParentExamples.start_only_misses_backslash

theorem multiple_parent_erase_once_slash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalSlashTraversal (erased false .slash) "dir/../../../secret"
) :=
CWE.MultipleParentExamples.one_removal_misses_slash

theorem multiple_parent_erase_once_backslash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalBackslashTraversal (erased true .backslash) "dir\\..\\..\\..\\secret"
) :=
CWE.MultipleParentExamples.one_removal_misses_backslash

theorem multiple_parent_surviving_slash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ErasedBefore (parentStep .slash) ((run .slash 3).occurrence 1) ((run .slash 2).occurrence 0)
) :=
CWE.MultipleParentExamples.erase_slash_preserves_later_occurrence

theorem multiple_parent_surviving_backslash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ErasedBefore (parentStep .backslash) ((run .backslash 3).occurrence 1) ((run .backslash 2).occurrence 0)
) :=
CWE.MultipleParentExamples.erase_backslash_preserves_later_occurrence

theorem multiple_parent_removed_not_surviving : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ¬ ErasedBefore (parentStep .slash) ((run .slash 3).occurrence 0) ((run .slash 2).occurrence 0)
) :=
CWE.MultipleParentExamples.erase_does_not_preserve_removed_occurrence

theorem multiple_parent_single_not_multiple : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ¬ 2 ≤ (run .slash 1).count
) :=
CWE.MultipleParentExamples.too_few_components_not_multiple

theorem multiple_parent_mixed_delimiters : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in MultipleInternalSlashTraversal (inputs true) "sub\\dir/../../../secret"
) :=
CWE.MultipleParentExamples.mixed_separator_boundary

theorem multiple_parent_guarded_all : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∀ backslashes input, ¬ MultipleInternalSlashTraversal (guarded backslashes) input ∧ ¬ MultipleInternalBackslashTraversal (guarded backslashes) input
) :=
CWE.MultipleParentExamples.guarded_all_forms_safe

theorem multiple_parent_guarded_erasure_all : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∀ backslashes separator input, ¬ MultipleInternalSlashTraversal (erasedGuarded backslashes separator) input ∧ ¬ MultipleInternalBackslashTraversal (erasedGuarded backslashes separator) input
) :=
CWE.MultipleParentExamples.erased_guarded_all_forms_safe

theorem multiple_parent_unsupported_backslash : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∀ input, ¬ MultipleInternalBackslashTraversal (inputs false) input
) :=
CWE.MultipleParentExamples.unsupported_backslash_no_escape

theorem multiple_parent_confined_multiple : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ¬ MultipleInternalSlashTraversal (inputs false) "outer/dir/../../file"
) :=
CWE.MultipleParentExamples.harmless_multiple_stays_confined

theorem multiple_parent_all_positions_render : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∀ (run : Run) index, index < run.count → (run.occurrence index).render = run.render
) :=
by intro run index within; exact CWE.ParentPathSyntax.Run.occurrence_render within

theorem multiple_parent_erasure_shorter : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∀ pattern original current, ErasedBefore pattern original current → current.before.length < original.before.length
) :=
by intro pattern original current transferred; exact transferred.before_shorter

theorem multiple_parent_original_run_bound : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in ∃ run : Run, run.separator = .slash ∧ 2 ≤ run.count ∧ run.render = "dir/../../../secret"
) :=
CWE.multipleParentTraversal_original_run_bound CWE.MultipleParentExamples.one_removal_misses_slash

theorem multiple_parent_gate_after_erasure : (
open CWE CWE.ParentPathSyntax CWE.MultipleParentExamples in select false .slash CWE.PathExamples.root "dir/../../../secret" = none
) :=
by rfl

theorem case_23_other_separator_without_27 : (
open CWE CWE.MultipleParentExamples in RelativePathTraversal (inputs true).directory.parent.restriction "..\\secret" ∧ ¬ MultipleInternalSlashTraversal (inputs true) "..\\secret"
) :=
open CWE CWE.MultipleParentExamples in ⟨dotDotBackslash_implies_relativePathTraversal ParentPathExamples.backslash_parent_escape, fun child => ParentPathExamples.normalization_does_not_change_original_backslash ((slashDotDotSlash_implies_dotDotSlashTraversal ∘ multipleInternalSlash_implies_slashDotDotSlashTraversal) child)⟩

theorem case_27_to_23 : (
open CWE in ∀ {R T D : Type} {m : MultipleParentInput R T D} {q : R}, MultipleInternalSlashTraversal m q → RelativePathTraversal m.directory.parent.restriction q
) :=
open CWE in dotDotSlash_implies_relativePathTraversal ∘ slashDotDotSlash_implies_dotDotSlashTraversal ∘ multipleInternalSlash_implies_slashDotDotSlashTraversal

theorem case_23_other_separator_without_31 : (
open CWE CWE.MultipleParentExamples in RelativePathTraversal (inputs true).directory.parent.restriction "../secret" ∧ ¬ MultipleInternalBackslashTraversal (inputs true) "../secret"
) :=
open CWE CWE.MultipleParentExamples in ⟨dotDotSlash_implies_relativePathTraversal ParentPathExamples.slash_spelling_remains_supported_on_windows, fun child => ParentPathExamples.normalization_does_not_change_original_slash ((backslashDotDotBackslash_implies_dotDotBackslashTraversal ∘ multipleInternalBackslash_implies_backslashDotDotBackslashTraversal) child)⟩

theorem case_31_to_23 : (
open CWE in ∀ {R T D : Type} {m : MultipleParentInput R T D} {q : R}, MultipleInternalBackslashTraversal m q → RelativePathTraversal m.directory.parent.restriction q
) :=
open CWE in dotDotBackslash_implies_relativePathTraversal ∘ backslashDotDotBackslash_implies_dotDotBackslashTraversal ∘ multipleInternalBackslash_implies_backslashDotDotBackslashTraversal

end VulnologyTests.Proofs.MultipleParentPaths
