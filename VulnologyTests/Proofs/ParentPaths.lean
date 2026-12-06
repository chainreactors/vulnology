import Vulnology.CWE.ParentPaths

namespace VulnologyTests.Proofs.ParentPaths

theorem parent_slash : (
open CWE CWE.ParentPathExamples in DotDotSlashTraversal (inputs false) "../secret"
) :=
CWE.ParentPathExamples.slash_parent_escape

theorem parent_internal_slash : (
open CWE CWE.ParentPathExamples in SlashDotDotSlashTraversal (inputs false) "sub/../../secret"
) :=
CWE.ParentPathExamples.internal_slash_escape

theorem parent_backslash : (
open CWE CWE.ParentPathExamples in DotDotBackslashTraversal (inputs true) "..\\secret"
) :=
CWE.ParentPathExamples.backslash_parent_escape

theorem parent_internal_backslash : (
open CWE CWE.ParentPathExamples in BackslashDotDotBackslashTraversal (inputs true) "sub\\..\\..\\secret"
) :=
CWE.ParentPathExamples.internal_backslash_escape

theorem parent_start_only_slash : (
open CWE CWE.ParentPathExamples in SlashDotDotSlashTraversal (startOnly false) "sub/../../secret"
) :=
CWE.ParentPathExamples.start_only_misses_slash

theorem parent_start_only_backslash : (
open CWE CWE.ParentPathExamples in BackslashDotDotBackslashTraversal (startOnly true) "sub\\..\\..\\secret"
) :=
CWE.ParentPathExamples.start_only_misses_backslash

theorem parent_leading_slash_blocked : (
open CWE CWE.ParentPathExamples in ¬ DotDotSlashTraversal (startOnly false) "../secret"
) :=
CWE.ParentPathExamples.start_only_blocks_leading_slash

theorem parent_leading_backslash_blocked : (
open CWE CWE.ParentPathExamples in ¬ DotDotBackslashTraversal (startOnly true) "..\\secret"
) :=
CWE.ParentPathExamples.start_only_blocks_leading_backslash

theorem parent_windows_slash : (
open CWE CWE.ParentPathExamples in DotDotSlashTraversal (inputs true) "../secret"
) :=
CWE.ParentPathExamples.slash_spelling_remains_supported_on_windows

theorem parent_unsupported_backslash : (
open CWE CWE.ParentPathExamples in ∀ input, ¬ DotDotBackslashTraversal (inputs false) input
) :=
CWE.ParentPathExamples.unsupported_delimiter_has_no_effect

theorem parent_original_slash : (
open CWE CWE.ParentPathExamples in ¬ DotDotBackslashTraversal (inputs true) "../secret"
) :=
CWE.ParentPathExamples.normalization_does_not_change_original_slash

theorem parent_original_backslash : (
open CWE CWE.ParentPathExamples in ¬ DotDotSlashTraversal (inputs true) "..\\secret"
) :=
CWE.ParentPathExamples.normalization_does_not_change_original_backslash

theorem parent_literal_dots : (
open CWE CWE.ParentPathExamples in ¬ (inputs true).applied "file../secret" ⟨"file".toList, .slash, "secret".toList⟩ "file../secret" ["secret"]
) :=
CWE.ParentPathExamples.lexical_dots_inside_name_are_not_navigation

theorem parent_wrong_source : (
open CWE CWE.ParentPathExamples in ¬ (inputs false).applied "../other" ⟨[], .slash, "secret".toList⟩ "../other" ["other"]
) :=
CWE.ParentPathExamples.different_input_cannot_supply_occurrence

theorem parent_guarded_paths : (
open CWE CWE.ParentPathExamples in ∀ backslashes input, ¬ PathTraversal (guarded backslashes).restriction input
) :=
CWE.ParentPathExamples.guarded_paths_safe

theorem parent_guarded_forms : (
open CWE CWE.ParentPathExamples in ∀ backslashes input, ¬ DotDotSlashTraversal (guarded backslashes) input ∧ ¬ SlashDotDotSlashTraversal (guarded backslashes) input ∧ ¬ DotDotBackslashTraversal (guarded backslashes) input ∧ ¬ BackslashDotDotBackslashTraversal (guarded backslashes) input
) :=
CWE.ParentPathExamples.guarded_all_forms_safe

theorem parent_harmless_parent : (
open CWE CWE.ParentPathExamples in ¬ DotDotSlashTraversal (inputs false) "sub/../file"
) :=
CWE.ParentPathExamples.harmless_parent_stays_confined

theorem parent_wrong_target_check : (
open CWE CWE.ParentPathExamples in preCanonicalSelect true CWE.PathExamples.root "..\\secret" = some ["secret"] ∧ ¬ CWE.PathExamples.beneath CWE.PathExamples.root ["secret"]
) :=
CWE.ParentPathExamples.pre_canonical_guard_checks_wrong_target

theorem parent_post_prepare_rejects : (
open CWE CWE.ParentPathExamples in select true CWE.PathExamples.root "..\\secret" = none
) :=
CWE.ParentPathExamples.post_canonical_guard_rejects_escape

theorem case_23_other_separator_without_24 : (
open CWE CWE.ParentPathExamples in RelativePathTraversal (inputs true).restriction "..\\secret" ∧ ¬ DotDotSlashTraversal (inputs true) "..\\secret"
) :=
open CWE CWE.ParentPathExamples in ⟨dotDotBackslash_implies_relativePathTraversal ParentPathExamples.backslash_parent_escape, fun child => ParentPathExamples.normalization_does_not_change_original_backslash (child)⟩

theorem case_24_to_23 : (
open CWE in ∀ {R T D : Type} {m : ParentPathInput R T D} {q : R}, DotDotSlashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in dotDotSlash_implies_relativePathTraversal

theorem case_23_other_separator_without_25 : (
open CWE CWE.ParentPathExamples in RelativePathTraversal (inputs true).restriction "..\\secret" ∧ ¬ SlashDotDotSlashTraversal (inputs true) "..\\secret"
) :=
open CWE CWE.ParentPathExamples in ⟨dotDotBackslash_implies_relativePathTraversal ParentPathExamples.backslash_parent_escape, fun child => ParentPathExamples.normalization_does_not_change_original_backslash ((slashDotDotSlash_implies_dotDotSlashTraversal) child)⟩

theorem case_25_to_23 : (
open CWE in ∀ {R T D : Type} {m : ParentPathInput R T D} {q : R}, SlashDotDotSlashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in dotDotSlash_implies_relativePathTraversal ∘ slashDotDotSlash_implies_dotDotSlashTraversal

theorem case_23_other_separator_without_28 : (
open CWE CWE.ParentPathExamples in RelativePathTraversal (inputs true).restriction "../secret" ∧ ¬ DotDotBackslashTraversal (inputs true) "../secret"
) :=
open CWE CWE.ParentPathExamples in ⟨dotDotSlash_implies_relativePathTraversal ParentPathExamples.slash_spelling_remains_supported_on_windows, fun child => ParentPathExamples.normalization_does_not_change_original_slash (child)⟩

theorem case_28_to_23 : (
open CWE in ∀ {R T D : Type} {m : ParentPathInput R T D} {q : R}, DotDotBackslashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in dotDotBackslash_implies_relativePathTraversal

theorem case_23_other_separator_without_29 : (
open CWE CWE.ParentPathExamples in RelativePathTraversal (inputs true).restriction "../secret" ∧ ¬ BackslashDotDotBackslashTraversal (inputs true) "../secret"
) :=
open CWE CWE.ParentPathExamples in ⟨dotDotSlash_implies_relativePathTraversal ParentPathExamples.slash_spelling_remains_supported_on_windows, fun child => ParentPathExamples.normalization_does_not_change_original_slash ((backslashDotDotBackslash_implies_dotDotBackslashTraversal) child)⟩

theorem case_29_to_23 : (
open CWE in ∀ {R T D : Type} {m : ParentPathInput R T D} {q : R}, BackslashDotDotBackslashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in dotDotBackslash_implies_relativePathTraversal ∘ backslashDotDotBackslash_implies_dotDotBackslashTraversal

end VulnologyTests.Proofs.ParentPaths
