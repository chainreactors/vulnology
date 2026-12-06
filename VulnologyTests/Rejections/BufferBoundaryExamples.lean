import VulnologyTests.Assert
import VulnologyExamples.BufferBoundaryExamples

namespace VulnologyTests.Rejections.BufferBoundaryExamples

-- buffer-boundary-reject-before-as-after
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer (raw extents) ⟨0, -1, false⟩
) :=
by exact CWE.BufferBoundaryExamples.read_before_start

-- buffer-boundary-reject-after-as-before
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer (raw extents) ⟨0, 4, false⟩
) :=
by exact CWE.BufferBoundaryExamples.read_at_exclusive_end

-- buffer-boundary-reject-address-as-access
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessAfterEndOfBuffer (addressOnly extents) ⟨0, 4, false⟩
) :=
by exact CWE.BufferBoundaryExamples.read_at_exclusive_end

-- buffer-boundary-reject-first-position-as-before
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in AccessBeforeStartOfBuffer (raw extents) ⟨0, 0, false⟩
) :=
by exact CWE.BufferBoundaryExamples.read_before_start

-- buffer-boundary-reject-request-as-exclusive
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in ¬ (AccessBeforeStartOfBuffer mixed () ∧ AccessAfterEndOfBuffer mixed ())
) :=
by exact CWE.BufferBoundary.same_position_cannot_cross_both 4 (-1)

-- buffer-boundary-reject-separate-write-as-overread
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in BufferOverread mixed ()
) :=
by exact CWE.BufferExamples.past_end_read

-- buffer-boundary-reject-separate-read-as-underwrite
expect_proof_error
example : (
open CWE CWE.BufferExamples CWE.BufferBoundaryExamples in BufferUnderwrite mixed ()
) :=
by exact CWE.BufferExamples.before_start_write

end VulnologyTests.Rejections.BufferBoundaryExamples
