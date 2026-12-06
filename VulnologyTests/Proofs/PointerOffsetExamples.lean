import VulnologyExamples.PointerOffsetExamples

namespace VulnologyTests.Proofs.PointerOffsetExamples

theorem pointer_offset_before_start : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel unchecked environment (request (-1)) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.before_start

theorem pointer_offset_beyond_end : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.beyond_end

theorem pointer_offset_wrong_offset_does_not_invent_a_native_result : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in run unchecked environment (request 5) = .executed ⟨.advanced buffer 5 1, .undefined⟩
) :=
by exact CWE.PointerOffsetExamples.wrong_offset_does_not_invent_a_native_result

theorem pointer_offset_one_past_is_permitted : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 4) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.one_past_is_permitted

theorem pointer_offset_zero_offset_is_permitted : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 0) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.zero_offset_is_permitted

theorem pointer_offset_enclosing_allocation_does_not_replace_intended_range : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel repaired environment (request 3) subBuffer) ()
) :=
by exact CWE.PointerOffsetExamples.enclosing_allocation_does_not_replace_intended_range

theorem pointer_offset_same_position_can_be_approved_end_or_forbidden_access : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 4) PositionValid) () ∧
    OutOfRangePointerOffset
      (offsetModel unchecked environment (request 4) (fun pointer position => BufferPositionValid pointer.extent position)) ()
) :=
by exact CWE.PointerOffsetExamples.same_position_can_be_approved_end_or_forbidden_access

theorem pointer_offset_scaling_defect_can_stay_in_range : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in IncorrectPointerScaling (scaleModel elementScaled environment
      ⟨42, .advanceBytes ⟨17, 0, 64, 4⟩ 8⟩) () ∧
    ¬ OutOfRangePointerOffset (offsetModel elementScaled environment
      ⟨42, .advanceBytes ⟨17, 0, 64, 4⟩ 8⟩ PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.scaling_defect_can_stay_in_range

theorem pointer_offset_offset_defect_need_not_be_a_scaling_defect : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) () ∧
    ¬ IncorrectPointerScaling (scaleModel unchecked environment (request 5)) ()
) :=
by exact CWE.PointerOffsetExamples.offset_defect_need_not_be_a_scaling_defect

theorem pointer_offset_rejected_arithmetic_is_not_a_witness : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in run repaired environment (request 5) = .error .outsideAllocation ∧
    ¬ OutOfRangePointerOffset (offsetModel repaired environment (request 5) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.rejected_arithmetic_is_not_a_witness

theorem pointer_offset_invalid_base_is_rejected : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in run unchecked environment ⟨43, .advanceBytes { buffer with offset := -1 } 1⟩ = .error .invalidPointer
) :=
by exact CWE.PointerOffsetExamples.invalid_base_is_rejected

theorem pointer_offset_constant_is_not_arithmetic : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in ¬ OutOfRangePointerOffset (offsetModel (.constant 99) environment (request 5) PositionValid) ()
) :=
by exact CWE.PointerOffsetExamples.constant_is_not_arithmetic

theorem pointer_offset_formation_does_not_manufacture_access : (
open CWE CWE.PointerExpressionProtocol CWE.PointerOffsetExamples in OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) () ∧
    ¬ ImproperBufferBounds noAccess ()
) :=
by exact CWE.PointerOffsetExamples.formation_does_not_manufacture_access

end VulnologyTests.Proofs.PointerOffsetExamples
