import Vulnology.CWE.PointerOffsetProtocol
import Vulnology.CWE.PointerOffsetRelations

namespace CWE.PointerOffsetExamples

open PointerExpressionProtocol

def environment : Environment := ⟨8⟩
def buffer : Pointer := ⟨17, 0, 4, 1⟩
def unchecked : Program := .interpret ⟨false, false, false, true⟩
def request (amount : Int) : Request := ⟨41, .advanceBytes buffer amount⟩

theorem before_start : OutOfRangePointerOffset (offsetModel unchecked environment (request (-1)) PositionValid) () :=
  ⟨trivial, buffer, -1, 1, ⟨.undefined, rfl⟩, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide⟩

theorem beyond_end : OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) () :=
  ⟨trivial, buffer, 5, 1, ⟨.undefined, rfl⟩, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide⟩

theorem wrong_offset_does_not_invent_a_native_result :
    run unchecked environment (request 5) = .executed ⟨.advanced buffer 5 1, .undefined⟩ := rfl

theorem one_past_is_permitted :
    ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 4) PositionValid) () := by
  rintro ⟨_, pointer, amount, stride, ⟨outcome, actual⟩, _, outside⟩
  obtain ⟨action, scale, _⟩ := actual_advance_operands actual
  cases action
  cases scale
  exact outside (by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide)

theorem zero_offset_is_permitted :
    ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 0) PositionValid) () := by
  rintro ⟨_, pointer, amount, stride, ⟨outcome, actual⟩, _, outside⟩
  obtain ⟨action, scale, _⟩ := actual_advance_operands actual
  cases action
  cases scale
  exact outside (by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide)

abbrev subBuffer (_ : Pointer) (position : Int) : Prop := 0 ≤ position ∧ position < 2

theorem enclosing_allocation_does_not_replace_intended_range :
    OutOfRangePointerOffset (offsetModel repaired environment (request 3) subBuffer) () :=
  ⟨trivial, buffer, 3, 1, ⟨.value 3, rfl⟩, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide⟩

theorem same_position_can_be_approved_end_or_forbidden_access :
    ¬ OutOfRangePointerOffset (offsetModel unchecked environment (request 4) PositionValid) () ∧
    OutOfRangePointerOffset
      (offsetModel unchecked environment (request 4) (fun pointer position => BufferPositionValid pointer.extent position)) () :=
  ⟨one_past_is_permitted, ⟨trivial, buffer, 4, 1, ⟨.value 4, rfl⟩, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide⟩⟩

theorem scaling_defect_can_stay_in_range :
    IncorrectPointerScaling (scaleModel elementScaled environment
      ⟨42, .advanceBytes ⟨17, 0, 64, 4⟩ 8⟩) () ∧
    ¬ OutOfRangePointerOffset (offsetModel elementScaled environment
      ⟨42, .advanceBytes ⟨17, 0, 64, 4⟩ 8⟩ PositionValid) () := by
  constructor
  · exact ⟨trivial, ⟨17, 0, 64, 4⟩, 8, 4, some 32, ⟨.value 32, rfl, rfl⟩, by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide⟩
  · rintro ⟨_, pointer, amount, stride, ⟨outcome, actual⟩, _, outside⟩
    obtain ⟨action, scale, _⟩ := actual_advance_operands actual
    cases action
    cases scale
    exact outside (by dsimp [offsetModel, PointerOffset.target, PositionValid, Valid, BufferPositionValid, buffer]; decide)

theorem offset_defect_need_not_be_a_scaling_defect :
    OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) () ∧
    ¬ IncorrectPointerScaling (scaleModel unchecked environment (request 5)) () := by
  refine ⟨beyond_end, ?_⟩
  apply intendedPointerScales_exclude_468
  rintro pointer amount stride result ⟨outcome, actual, _⟩
  exact (actual_advance_operands actual).2.1

theorem rejected_arithmetic_is_not_a_witness :
    run repaired environment (request 5) = .error .outsideAllocation ∧
    ¬ OutOfRangePointerOffset (offsetModel repaired environment (request 5) PositionValid) () :=
  ⟨rfl, repaired_no_823 _ _⟩

theorem invalid_base_is_rejected :
    run unchecked environment ⟨43, .advanceBytes { buffer with offset := -1 } 1⟩ = .error .invalidPointer := rfl

theorem constant_is_not_arithmetic :
    ¬ OutOfRangePointerOffset (offsetModel (.constant 99) environment (request 5) PositionValid) () := by
  rintro ⟨_, _, _, _, ⟨_, actual⟩, _, _⟩
  cases actual

def noAccess : BufferAccess Unit Unit where
  inScope _ := True
  extent _ := 4
  reads _ _ _ := False
  writes _ _ _ := False

theorem formation_does_not_manufacture_access :
    OutOfRangePointerOffset (offsetModel unchecked environment (request 5) PositionValid) () ∧
    ¬ ImproperBufferBounds noAccess () := by
  refine ⟨beyond_end, ?_⟩
  rintro ⟨_, _, _, read | write, _⟩ <;> contradiction

end CWE.PointerOffsetExamples
