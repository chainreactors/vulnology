import Vulnology.Mod.DataTransformation

namespace VulnologyTests.Proofs.DataTransformation

theorem collapse_nested_parent : (
open CWE CWE.TransformationExamples in UnsafeDataCollapse singlePass "....//".toList
) :=
CWE.TransformationExamples.nested_parent_is_exposed

theorem collapse_actual_reduction : (
open CWE CWE.TransformationExamples in stripParent "....//".toList = "../".toList ∧ (stripParent "....//".toList).length < "....//".toList.length
) :=
CWE.TransformationExamples.collapse_has_actual_reduction

theorem collapse_safe_reduction : (
open CWE CWE.TransformationExamples in ¬ UnsafeDataCollapse singlePass "../file".toList
) :=
CWE.TransformationExamples.harmless_reduction_is_not_collapse

theorem collapse_unchanged_unsafe : (
open CWE CWE.TransformationExamples in ¬ UnsafeDataCollapse (filtering id noParent) "../".toList
) :=
CWE.TransformationExamples.unsafe_unchanged_is_not_collapse

theorem collapse_unperformed : (
open CWE CWE.TransformationExamples in ¬ UnsafeDataCollapse (filtering stripParent noParent (fun _ _ => False)) "....//".toList
) :=
CWE.TransformationExamples.unperformed_reduction_is_not_collapse

theorem collapse_checked_all_inputs : (
open CWE CWE.TransformationExamples in ∀ input, ¬ UnsafeDataCollapse checkedFilter input
) :=
CWE.TransformationExamples.checked_all_inputs_safe

theorem collapse_checked_rejects : (
open CWE CWE.TransformationExamples in DataTransform.transformThenValidate stripParent noParent "....//".toList = none
) :=
CWE.TransformationExamples.checked_rejects_new_parent

theorem collapse_subsequence : (
∀ (pattern input : List Char), List.Sublist (DataTransform.eraseFirst pattern input) input
) :=
DataTransform.eraseFirst_sublist

end VulnologyTests.Proofs.DataTransformation
