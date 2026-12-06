import Vulnology.Mod.PathRestriction

namespace VulnologyTests.Proofs.PathRestriction

theorem path_parent_escape : (
open CWE CWE.PathExamples in RelativePathTraversal paths "../secret"
) :=
CWE.PathExamples.parent_escape

theorem path_absolute_escape : (
open CWE CWE.PathExamples in AbsolutePathTraversal paths "/secret"
) :=
CWE.PathExamples.absolute_escape

theorem path_parent_attribution : (
open CWE CWE.PathExamples in PathTraversal paths "../secret"
) :=
CWE.PathExamples.parent_lifts_to_path

theorem path_absolute_attribution : (
open CWE CWE.PathExamples in PathTraversal paths "/secret"
) :=
CWE.PathExamples.absolute_lifts_to_path

theorem path_used_reference : (
open CWE CWE.PathExamples in IncorrectlyResolvedReference paths.reference "../secret"
) :=
CWE.PathExamples.used_parent_lifts_to_reference

theorem path_harmless_parent : (
open CWE CWE.PathExamples in ¬ PathTraversal paths "sub/../file"
) :=
CWE.PathExamples.harmless_parent_is_confined

theorem path_dots_in_name : (
open CWE CWE.PathExamples in ¬ PathTraversal paths "file..name"
) :=
CWE.PathExamples.dots_inside_name_are_not_navigation

theorem path_unused_reference : (
open CWE CWE.PathExamples in PathTraversal unconsumed "../secret" ∧ ¬ IncorrectlyResolvedReference unconsumed.reference "../secret"
) :=
CWE.PathExamples.escape_does_not_imply_resource_use

theorem path_internal_reference : (
open CWE CWE.PathExamples in IncorrectlyResolvedReference internalName.reference "../secret" ∧ ¬ PathTraversal internalName "../secret"
) :=
CWE.PathExamples.internal_reference_can_escape_without_external_path_traversal

theorem path_guarded_all_inputs : (
open CWE CWE.PathExamples in ∀ base input, ¬ PathTraversal (guarded base) input
) :=
CWE.PathExamples.guarded_all_paths_safe

theorem path_wrong_root : (
open CWE CWE.PathExamples in PathTraversal wrongRootGuard "../secret"
) :=
CWE.PathExamples.checking_another_root_is_not_sufficient

theorem path_spelling_prefix : (
open CWE CWE.PathExamples in "/sandbox".toList.isPrefixOf "/sandbox-other/secret".toList = true ∧ PathTraversal paths "/sandbox-other/secret"
) :=
CWE.PathExamples.string_prefix_is_not_directory_membership

theorem path_parent_not_rooted : (
open CWE CWE.PathExamples in ¬ AbsolutePathTraversal paths "../secret"
) :=
CWE.PathExamples.relative_input_is_not_absolute_redirection

theorem path_rooted_not_parent : (
open CWE CWE.PathExamples in ¬ RelativePathTraversal paths "/secret"
) :=
CWE.PathExamples.absolute_input_without_parent_is_not_relative

theorem case_23_to_22 : (
open CWE in ∀ {Q R D : Type} {m : PathRestriction Q R D} {q : Q}, RelativePathTraversal m q → PathTraversal m q
) :=
CWE.relativePathTraversal_implies_pathTraversal

theorem case_22_without_23 : (
open CWE CWE.PathExamples in PathTraversal paths "/secret" ∧ ¬ RelativePathTraversal paths "/secret"
) :=
open CWE.PathExamples in ⟨absolute_lifts_to_path, absolute_input_without_parent_is_not_relative⟩

theorem case_36_to_22 : (
open CWE in ∀ {Q R D : Type} {m : PathRestriction Q R D} {q : Q}, AbsolutePathTraversal m q → PathTraversal m q
) :=
CWE.absolutePathTraversal_implies_pathTraversal

theorem case_22_without_36 : (
open CWE CWE.PathExamples in PathTraversal paths "../secret" ∧ ¬ AbsolutePathTraversal paths "../secret"
) :=
open CWE.PathExamples in ⟨parent_lifts_to_path, relative_input_is_not_absolute_redirection⟩

theorem case_22_to_706 : (
open CWE in ∀ {Q R D : Type} {m : PathRestriction Q R D} {q : Q}, PathTraversal m q → (∀ path target, m.Escape q path target → m.reference.uses q path target) → IncorrectlyResolvedReference m.reference q
) :=
CWE.usedPathTraversal_implies_incorrectResolution

end VulnologyTests.Proofs.PathRestriction
