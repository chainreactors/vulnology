import Vulnology.CWE.DirectoryParentPaths

namespace VulnologyTests.Proofs.DirectoryParentPaths

theorem directory_parent_slash : (
open CWE CWE.DirectoryParentExamples in DirectoryParentSlashTraversal (inputs false) "sub/dir/../../../secret"
) :=
CWE.DirectoryParentExamples.slash_directory_escape

theorem directory_parent_backslash : (
open CWE CWE.DirectoryParentExamples in DirectoryParentBackslashTraversal (inputs true) "sub\\dir\\..\\..\\..\\secret"
) :=
CWE.DirectoryParentExamples.backslash_directory_escape

theorem directory_parent_start_only_slash : (
open CWE CWE.DirectoryParentExamples in DirectoryParentSlashTraversal (startOnly false) "sub/dir/../../../secret"
) :=
CWE.DirectoryParentExamples.start_only_misses_directory_slash

theorem directory_parent_start_only_backslash : (
open CWE CWE.DirectoryParentExamples in DirectoryParentBackslashTraversal (startOnly true) "sub\\dir\\..\\..\\..\\secret"
) :=
CWE.DirectoryParentExamples.start_only_misses_directory_backslash

theorem directory_parent_empty_not_name : (
open CWE CWE.DirectoryParentExamples in ∀ backslashes input separator, ¬ (inputs backslashes).approvedName input separator []
) :=
CWE.DirectoryParentExamples.empty_is_not_directory

theorem directory_parent_parent_not_name : (
open CWE CWE.DirectoryParentExamples in ∀ backslashes input separator, ¬ (inputs backslashes).approvedName input separator ['.', '.']
) :=
CWE.DirectoryParentExamples.parent_is_not_directory

theorem directory_parent_separator_not_name : (
open CWE CWE.DirectoryParentExamples in ∀ backslashes input separator, ¬ (inputs backslashes).approvedName input separator ['a', separator.character, 'b']
) :=
CWE.DirectoryParentExamples.own_separator_splits_directory

theorem directory_parent_unix_literal_backslash : (
open CWE CWE.DirectoryParentExamples in (inputs false).approvedName "request" .slash "dir\\name".toList
) :=
CWE.DirectoryParentExamples.unix_backslash_can_be_directory_data

theorem directory_parent_windows_delimiter_backslash : (
open CWE CWE.DirectoryParentExamples in ¬ (inputs true).approvedName "request" .slash "dir\\name".toList
) :=
CWE.DirectoryParentExamples.windows_backslash_is_not_directory_data

theorem directory_parent_guarded_all : (
open CWE CWE.DirectoryParentExamples in ∀ backslashes input, ¬ DirectoryParentSlashTraversal (guarded backslashes) input ∧ ¬ DirectoryParentBackslashTraversal (guarded backslashes) input
) :=
CWE.DirectoryParentExamples.safe_parent_excludes_directory_forms

theorem directory_parent_unsupported_delimiter : (
open CWE CWE.DirectoryParentExamples in ∀ input, ¬ DirectoryParentBackslashTraversal (inputs false) input
) :=
CWE.DirectoryParentExamples.unsupported_backslash_excludes_directory_form

theorem case_23_other_separator_without_26 : (
open CWE CWE.DirectoryParentExamples in RelativePathTraversal (inputs true).parent.restriction "..\\secret" ∧ ¬ DirectoryParentSlashTraversal (inputs true) "..\\secret"
) :=
open CWE CWE.DirectoryParentExamples in ⟨dotDotBackslash_implies_relativePathTraversal ParentPathExamples.backslash_parent_escape, fun child => ParentPathExamples.normalization_does_not_change_original_backslash ((slashDotDotSlash_implies_dotDotSlashTraversal ∘ directoryParentSlash_implies_slashDotDotSlashTraversal) child)⟩

theorem case_26_to_23 : (
open CWE in ∀ {R T D : Type} {m : DirectoryParentInput R T D} {q : R}, DirectoryParentSlashTraversal m q → RelativePathTraversal m.parent.restriction q
) :=
open CWE in dotDotSlash_implies_relativePathTraversal ∘ slashDotDotSlash_implies_dotDotSlashTraversal ∘ directoryParentSlash_implies_slashDotDotSlashTraversal

theorem case_23_other_separator_without_30 : (
open CWE CWE.DirectoryParentExamples in RelativePathTraversal (inputs true).parent.restriction "../secret" ∧ ¬ DirectoryParentBackslashTraversal (inputs true) "../secret"
) :=
open CWE CWE.DirectoryParentExamples in ⟨dotDotSlash_implies_relativePathTraversal ParentPathExamples.slash_spelling_remains_supported_on_windows, fun child => ParentPathExamples.normalization_does_not_change_original_slash ((backslashDotDotBackslash_implies_dotDotBackslashTraversal ∘ directoryParentBackslash_implies_backslashDotDotBackslashTraversal) child)⟩

theorem case_30_to_23 : (
open CWE in ∀ {R T D : Type} {m : DirectoryParentInput R T D} {q : R}, DirectoryParentBackslashTraversal m q → RelativePathTraversal m.parent.restriction q
) :=
open CWE in dotDotBackslash_implies_relativePathTraversal ∘ backslashDotDotBackslash_implies_dotDotBackslashTraversal ∘ directoryParentBackslash_implies_backslashDotDotBackslashTraversal

end VulnologyTests.Proofs.DirectoryParentPaths
