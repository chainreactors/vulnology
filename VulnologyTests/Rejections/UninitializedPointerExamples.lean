import VulnologyTests.Assert
import VulnologyExamples.UninitializedPointerExamples

namespace VulnologyTests.Rejections.UninitializedPointerExamples

-- uninitialized-pointer-reject-initialized-as-missing
expect_proof_error
example : (
open CWE CWE.UninitializedPointerExamples in AccessOfUninitializedPointer initialized.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.actual_pointer_use

-- uninitialized-pointer-reject-unknown-as-missing
expect_proof_error
example : (
open CWE CWE.UninitializedPointerExamples in AccessOfUninitializedPointer unknown.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.actual_pointer_use

-- uninitialized-pointer-reject-unused-as-used
expect_proof_error
example : (
open CWE CWE.UninitializedPointerExamples in AccessOfUninitializedPointer noUse pointer ()
) :=
by exact CWE.UninitializedPointerExamples.actual_pointer_use

-- uninitialized-pointer-reject-raw-as-safe
expect_proof_error
example : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer raw.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.initialized_pointer_is_not_824

end VulnologyTests.Rejections.UninitializedPointerExamples
