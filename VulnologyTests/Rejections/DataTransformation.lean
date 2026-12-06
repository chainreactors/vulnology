import VulnologyTests.Assert
import Vulnology.Mod.DataTransformation

namespace VulnologyTests.Rejections.DataTransformation

-- collapse-safe-output-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples in UnsafeDataCollapse singlePass "../file".toList
) :=
CWE.TransformationExamples.nested_parent_is_exposed

-- collapse-unchanged-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples in UnsafeDataCollapse (filtering id noParent) "../".toList
) :=
CWE.TransformationExamples.nested_parent_is_exposed

-- collapse-unperformed-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples in UnsafeDataCollapse (filtering stripParent noParent (fun _ _ => False)) "....//".toList
) :=
CWE.TransformationExamples.nested_parent_is_exposed

-- collapse-checked-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples in UnsafeDataCollapse checkedFilter "....//".toList
) :=
CWE.TransformationExamples.nested_parent_is_exposed

end VulnologyTests.Rejections.DataTransformation
