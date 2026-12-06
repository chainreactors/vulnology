import VulnologyTests.Assert
import VulnologyExamples.ReferenceCountExamples

namespace VulnologyTests.Rejections.ReferenceCountExamples

-- reference-count-reject-correct-increment
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate (observed 1 2 2).model
) :=
CWE.ReferenceCountExamples.missing_increment

-- reference-count-reject-approved-unchanged
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate (observed 2 2 2).model
) :=
CWE.ReferenceCountExamples.missing_decrement

-- reference-count-reject-approved-pinned
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate (observed 255 255 255).model
) :=
CWE.ReferenceCountExamples.unapproved_saturation_is_error

-- reference-count-reject-arithmetic-as-management
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate ordinaryCounter.model
) :=
CWE.ReferenceCountExamples.wrapped_reference_count_is_error

-- reference-count-reject-unexecuted
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate unexecuted.model
) :=
CWE.ReferenceCountExamples.missing_increment

-- reference-count-reject-other-lifetime
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate otherLifetime.model
) :=
CWE.ReferenceCountExamples.missing_increment

-- reference-count-reject-unreachable
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate unreachable
) :=
CWE.ReferenceCountExamples.missing_increment

-- reference-count-reject-unrelated-parent
expect_proof_error
example : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperResourceControl unrelatedControl.protocol unrelatedControl.initial
) :=
CWE.ReferenceCountExamples.missing_update_has_resource_control_failure

end VulnologyTests.Rejections.ReferenceCountExamples
