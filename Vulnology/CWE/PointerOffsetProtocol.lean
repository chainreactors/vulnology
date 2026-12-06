import Vulnology.CWE.PointerOffsetModel
import Vulnology.CWE.PointerExpressionProtocol

namespace CWE.PointerExpressionProtocol

def uncheckedBytes : Program := .interpret ⟨false, false, false, true⟩

/-- The existing interpreter's actual arithmetic event is shared with scaling
inspection. The intended range is supplied independently and is not inferred
from the interpreter's enclosing allocation check. -/
def offsetModel (program : Program) (environment : Environment) (request : Request)
    (permitted : Pointer → Int → Prop) : PointerOffset Unit Pointer where
  inScope _ := True
  advances _ pointer amount stride := ∃ outcome, Actual program environment request (.advanced pointer amount stride) outcome
  validBase _ := Valid
  position := Pointer.offset
  permitted _ := permitted

theorem advance_has_valid_base {policy pointer amount execution}
    (actual : advance policy pointer amount = .executed execution) : Valid pointer := by
  unfold advance at actual
  split at actual
  · assumption
  · cases actual

theorem checked_advance_has_valid_target {policy pointer amount execution}
    (checked : policy.rejectOutside = true)
    (actual : advance policy pointer amount = .executed execution) :
    PositionValid pointer (pointer.offset + amount * (if policy.scaleByteAmount then pointer.stride else 1)) := by
  by_cases valid : Valid pointer
  · by_cases scaled : policy.scaleByteAmount = true
    all_goals
      by_cases bounds : PositionValid pointer
        (pointer.offset + amount * (if policy.scaleByteAmount then pointer.stride else 1))
      all_goals simp_all [advance]
  · simp [advance, valid] at actual

theorem actual_advance_operands {policy environment request pointer amount stride outcome}
    (actual : Actual (.interpret policy) environment request (.advanced pointer amount stride) outcome) :
    request.action = .advanceBytes pointer amount ∧
      stride = (if policy.scaleByteAmount then pointer.stride else 1) ∧ Valid pointer := by
  simp only [Actual, run] at actual
  split at actual
  · cases action : request.action with
    | dataSize selected =>
      simp only [action] at actual
      have event := query_event actual
      split at event <;> contradiction
    | advanceBytes selected value =>
      simp only [action] at actual
      have event := advance_event actual
      cases event
      exact ⟨rfl, rfl, advance_has_valid_base actual⟩
    | sizeFromPointers left right =>
      simp only [action] at actual
      have event := distance_event actual
      contradiction
  · cases actual

theorem run_advance_event {policy environment occurrence pointer amount execution}
    (actual : run (.interpret policy) environment ⟨occurrence, .advanceBytes pointer amount⟩ = .executed execution) :
    execution.event = .advanced pointer amount (if policy.scaleByteAmount then pointer.stride else 1) := by
  simp only [run] at actual
  split at actual
  · exact advance_event actual
  · cases actual

theorem checked_arithmetic_has_valid_target {policy environment request pointer amount stride outcome}
    (checked : policy.rejectOutside = true)
    (actual : Actual (.interpret policy) environment request (.advanced pointer amount stride) outcome) :
    PositionValid pointer (pointer.offset + amount * (stride : Int)) := by
  obtain ⟨action, scale, _⟩ := actual_advance_operands actual
  simp only [Actual, run] at actual
  split at actual
  · simp only [action] at actual
    rw [scale]
    exact checked_advance_has_valid_target checked actual
  · cases actual

/-- An allocation check proves this property only when its accepted positions
also belong to the independent intended range, including any end sentinel. -/
theorem checked_no_823 (policy environment request permitted)
    (checked : policy.rejectOutside = true)
    (aligned : ∀ pointer position, PositionValid pointer position → permitted pointer position) :
    ¬ OutOfRangePointerOffset (offsetModel (.interpret policy) environment request permitted) () := by
  apply permittedPointerOffsets_exclude_823
  rintro pointer amount stride ⟨outcome, actual⟩ _
  exact aligned pointer _ (checked_arithmetic_has_valid_target checked actual)

theorem repaired_no_823 (environment request) :
    ¬ OutOfRangePointerOffset (offsetModel repaired environment request PositionValid) () :=
  checked_no_823 _ _ _ _ rfl (fun _ _ inside => inside)

end CWE.PointerExpressionProtocol
