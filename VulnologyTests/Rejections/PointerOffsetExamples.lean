import VulnologyTests.Assert
import VulnologyExamples.PointerOffsetExamples

namespace VulnologyTests.Rejections.PointerOffsetExamples

-- pointer-offset-reject-one-past-as-wrong
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel unchecked environment (request 4) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.before_start

-- pointer-offset-reject-undefined-as-native-return
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in run unchecked environment (request 5) = .executed ⟨.advanced buffer 5 1, .value 5⟩
) :=
by exact CWE.PointerOffsetExamples.wrong_offset_does_not_invent_a_native_result

-- pointer-offset-reject-formation-as-access
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ImproperBufferBounds noAccess ()
) :=
by exact CWE.PointerOffsetExamples.formation_does_not_manufacture_access

-- pointer-offset-reject-allocation-as-intended-range
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ¬ OutOfRangePointerOffset (offsetModel repaired environment (request 3) subBuffer) ()
) :=
by exact CWE.PointerOffsetExamples.rejected_arithmetic_is_not_a_witness

-- pointer-offset-reject-constant-as-arithmetic
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel (.constant 99) environment (request 5) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.beyond_end

end VulnologyTests.Rejections.PointerOffsetExamples
