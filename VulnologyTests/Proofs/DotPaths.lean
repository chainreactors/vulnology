import Vulnology.CWE.DotPaths

namespace VulnologyTests.Proofs.DotPaths

theorem dot_path_native_triple : (
open CWE CWE.DotPathExamples in TripleDotTraversal legacy ".../secret"
) :=
CWE.DotPathExamples.native_triple

theorem dot_path_native_quad : (
open CWE CWE.DotPathExamples in MultipleDotTraversal legacy "....\\secret"
) :=
CWE.DotPathExamples.native_quad

theorem dot_path_collapsed_triple : (
open CWE CWE.DotPathExamples in TripleDotTraversal tripleCollapse "...//secret"
) :=
CWE.DotPathExamples.collapsed_triple

theorem dot_path_collapsed_quad : (
open CWE CWE.DotPathExamples in MultipleDotTraversal quadCollapse "....///secret"
) :=
CWE.DotPathExamples.collapsed_quad

theorem dot_path_collapsed_doubled : (
open CWE CWE.DotPathExamples in DoubledDotDotSlashTraversal doubledCollapse "....//secret"
) :=
CWE.DotPathExamples.collapsed_doubled

theorem dot_path_collapsed_pair : (
open CWE CWE.DotPathExamples in DoubledDotDotSlashTraversal pairCollapse "....//secret"
) :=
CWE.DotPathExamples.collapsed_dot_pair

theorem dot_path_collapsed_nested : (
open CWE CWE.DotPathExamples in DoubledTripleDotSlashTraversal nestedCollapse ".../...//secret"
) :=
CWE.DotPathExamples.collapsed_nested

theorem dot_path_triple_filter_evidence : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter stripCurrent) "...//secret".toList
) :=
CWE.DotPathExamples.triple_filter_collapses

theorem dot_path_quad_filter_evidence : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter stripCurrentTwice) "....///secret".toList
) :=
CWE.DotPathExamples.quad_filter_collapses

theorem dot_path_doubled_filter_evidence : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter CWE.TransformationExamples.stripParent) "....//secret".toList
) :=
CWE.DotPathExamples.doubled_filter_collapses

theorem dot_path_pair_filter_evidence : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter stripDotPair) "....//secret".toList
) :=
CWE.DotPathExamples.pair_filter_collapses

theorem dot_path_nested_filter_evidence : (
open CWE CWE.DotPathExamples in UnsafeDataCollapse (directoryFilter stripParentTwice) ".../...//secret".toList
) :=
CWE.DotPathExamples.nested_filter_collapses

theorem dot_path_native_parent_counts : (
open CWE CWE.DotPathExamples in legacyConstruct ".../secret" = "../../secret" ∧ legacyConstruct "..../secret" = "../../../secret"
) :=
CWE.DotPathExamples.native_parent_counts

theorem dot_path_native_not_deletion : (
open CWE CWE.DotPathExamples in ¬ List.Sublist (legacyConstruct ".../secret").toList ".../secret".toList
) :=
CWE.DotPathExamples.native_expansion_is_not_deletion

theorem dot_path_whole_component : (
open CWE CWE.DotPathExamples in ¬ dotBody ⟨[], "...".toList, "./secret".toList⟩
) :=
CWE.DotPathExamples.triple_substring_is_not_a_whole_quad_component

theorem dot_path_literal_triple : (
open CWE CWE.DotPathExamples in ¬ TripleDotTraversal (inputs id dotBody) ".../secret"
) :=
CWE.DotPathExamples.literal_triple_safe

theorem dot_path_literal_quad : (
open CWE CWE.DotPathExamples in ¬ MultipleDotTraversal (inputs id dotBody) "....//secret"
) :=
CWE.DotPathExamples.literal_quad_safe

theorem dot_path_literal_doubled : (
open CWE CWE.DotPathExamples in ¬ DoubledDotDotSlashTraversal (inputs id (patternBody "....//".toList)) "....//secret"
) :=
CWE.DotPathExamples.literal_doubled_safe

theorem dot_path_nested_intermediate : (
open CWE CWE.DotPathExamples in ¬ DoubledTripleDotSlashTraversal (inputs (textTransform CWE.TransformationExamples.stripParent) (patternBody ".../...//".toList)) ".../...//secret"
) :=
CWE.DotPathExamples.nested_intermediate_not_escape

theorem dot_path_nested_stages : (
open CWE CWE.DotPathExamples in textTransform CWE.TransformationExamples.stripParent ".../...//secret" = "....//secret" ∧ textTransform stripParentTwice ".../...//secret" = "../secret"
) :=
CWE.DotPathExamples.nested_stages

theorem dot_path_wrong_source : (
open CWE CWE.DotPathExamples in ¬ legacy.applied ".../other" ⟨[], "...".toList, "/secret".toList⟩ "../../other" ["other"]
) :=
CWE.DotPathExamples.wrong_source_cannot_supply_fragment

theorem dot_path_intermediate_not_collapse : (
open CWE CWE.DotPathExamples in ¬ UnsafeDataCollapse (directoryFilter CWE.TransformationExamples.stripParent) ".../...//secret".toList
) :=
CWE.DotPathExamples.nested_intermediate_not_unsafe_collapse

theorem dot_path_duplicate_separators : (
open CWE CWE.DotPathExamples in CWE.PathExamples.resolve CWE.PathExamples.root "..//secret" = CWE.PathExamples.resolve CWE.PathExamples.root "../secret"
) :=
CWE.DotPathExamples.collapsed_duplicate_separators

theorem dot_path_guarded_all : (
open CWE CWE.DotPathExamples in ∀ transform enabled input, ¬ TripleDotTraversal (guarded transform enabled) input ∧ ¬ MultipleDotTraversal (guarded transform enabled) input ∧ ¬ DoubledDotDotSlashTraversal (guarded transform enabled) input ∧ ¬ DoubledTripleDotSlashTraversal (guarded transform enabled) input
) :=
CWE.DotPathExamples.guarded_all_forms_safe

theorem dot_path_raw_target_not_actual : (
open CWE CWE.DotPathExamples in CWE.PathExamples.beneath CWE.PathExamples.root (CWE.PathExamples.resolve CWE.PathExamples.root ".../secret") ∧ ¬ CWE.PathExamples.beneath CWE.PathExamples.root (CWE.PathExamples.resolve CWE.PathExamples.root (legacyConstruct ".../secret"))
) :=
by decide

theorem dot_path_guarded_output : (
open CWE CWE.DotPathExamples in ∀ transform base input returned, select transform base input = some returned → CWE.PathExamples.beneath base returned
) :=
by intro transform base input returned delivered; exact CWE.DotPathExamples.select_returns_confined delivered

theorem case_23_ordinary_parent_without_32 : (
open CWE CWE.DotPathExamples in RelativePathTraversal (inputs id dotBody).restriction "../secret" ∧ ¬ TripleDotTraversal (inputs id dotBody) "../secret"
) :=
open CWE CWE.DotPathExamples in by
  refine ⟨PathExamples.parent_escape, ?_⟩
  intro child
  obtain ⟨_, f, path, target, form, applied, _⟩ := child
  have count := f.value_count_le ('.')
  rw [show f.render = "../secret" from applied.1, form] at count
  exact (by decide : ¬ 3 ≤ 2) count

theorem case_32_to_23 : (
open CWE in ∀ {R T D : Type} {m : RelativePathInput R T D} {q : R}, TripleDotTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in tripleDot_implies_relativePathTraversal

theorem case_23_ordinary_parent_without_33 : (
open CWE CWE.DotPathExamples in RelativePathTraversal (inputs id dotBody).restriction "../secret" ∧ ¬ MultipleDotTraversal (inputs id dotBody) "../secret"
) :=
open CWE CWE.DotPathExamples in by
  refine ⟨PathExamples.parent_escape, ?_⟩
  intro child
  obtain ⟨_, f, path, target, form, applied, _⟩ := child
  have count := f.value_count_le ('.')
  rw [show f.render = "../secret" from applied.1, form] at count
  exact (by decide : ¬ 4 ≤ 2) count

theorem case_33_to_23 : (
open CWE in ∀ {R T D : Type} {m : RelativePathInput R T D} {q : R}, MultipleDotTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in multipleDot_implies_relativePathTraversal

theorem case_23_ordinary_parent_without_34 : (
open CWE CWE.DotPathExamples in RelativePathTraversal (inputs id dotBody).restriction "../secret" ∧ ¬ DoubledDotDotSlashTraversal (inputs id dotBody) "../secret"
) :=
open CWE CWE.DotPathExamples in by
  refine ⟨PathExamples.parent_escape, ?_⟩
  intro child
  obtain ⟨_, f, path, target, form, applied, _⟩ := child
  have count := f.value_count_le ('.')
  rw [show f.render = "../secret" from applied.1, form] at count
  exact (by decide : ¬ 4 ≤ 2) count

theorem case_34_to_23 : (
open CWE in ∀ {R T D : Type} {m : RelativePathInput R T D} {q : R}, DoubledDotDotSlashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in doubledDotDotSlash_implies_relativePathTraversal

theorem case_23_ordinary_parent_without_35 : (
open CWE CWE.DotPathExamples in RelativePathTraversal (inputs id dotBody).restriction "../secret" ∧ ¬ DoubledTripleDotSlashTraversal (inputs id dotBody) "../secret"
) :=
open CWE CWE.DotPathExamples in by
  refine ⟨PathExamples.parent_escape, ?_⟩
  intro child
  obtain ⟨_, f, path, target, form, applied, _⟩ := child
  have count := f.value_count_le ('.')
  rw [show f.render = "../secret" from applied.1, form] at count
  exact (by decide : ¬ 6 ≤ 2) count

theorem case_35_to_23 : (
open CWE in ∀ {R T D : Type} {m : RelativePathInput R T D} {q : R}, DoubledTripleDotSlashTraversal m q → RelativePathTraversal m.restriction q
) :=
open CWE in doubledTripleDotSlash_implies_relativePathTraversal

end VulnologyTests.Proofs.DotPaths
