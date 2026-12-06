import Vulnology.CWE.IntegerShiftProtocol

namespace CWE.IntegerShiftExamples

open IntegerShiftProtocol

theorem repaired_excludes (request) : ¬ IncorrectBitwiseShiftOfInteger (model repaired request) () := by
  apply validActualShiftCounts_excludes_1335
  rintro word direction amount ⟨execution, performed, rfl, rfl, rfl⟩
  exact repaired_count_valid performed

theorem actual_bad_count (operation request)
    (performed : ∃ execution, operation request = .executed execution)
    (invalid : request.amount < 0 ∨ (request.width : Int) ≤ request.amount) :
    IncorrectBitwiseShiftOfInteger (model operation request) () := by
  rcases performed with ⟨execution, actual⟩
  exact ⟨trivial, execution.operand.word, request.direction, request.amount,
    ⟨execution, actual, rfl, rfl, rfl⟩, invalid⟩

theorem rejected_not_executed {operation request reason} (rejected : operation request = .error reason) :
    ¬ IncorrectBitwiseShiftOfInteger (model operation request) () := by
  rintro ⟨_, _, _, _, ⟨execution, performed, _⟩, _⟩
  rw [rejected] at performed
  cases performed

theorem actual_count_valid_excludes (operation request) (valid : ValidCount request) :
    ¬ IncorrectBitwiseShiftOfInteger (model operation request) () := by
  apply validActualShiftCounts_excludes_1335
  rintro word direction amount ⟨execution, _, rfl, rfl, rfl⟩
  exact valid

abbrev request : Request := ⟨40, 8, 3, .left, 1⟩
abbrev negative : Request := { request with amount := -1 }
abbrev equalWidth : Request := { request with amount := 8 }
abbrev overWidth : Request := { request with amount := 9 }

theorem negative_execution : IncorrectBitwiseShiftOfInteger (model unchecked negative) () :=
  actual_bad_count unchecked negative ⟨_, rfl⟩ (Or.inl (by decide))

theorem equal_width_execution : IncorrectBitwiseShiftOfInteger (model unchecked equalWidth) () :=
  actual_bad_count unchecked equalWidth ⟨_, rfl⟩ (Or.inr (by decide))

theorem over_width_execution : IncorrectBitwiseShiftOfInteger (model unchecked overWidth) () :=
  actual_bad_count unchecked overWidth ⟨_, rfl⟩ (Or.inr (by decide))

theorem negative_right_execution :
    IncorrectBitwiseShiftOfInteger (model unchecked { negative with direction := .right }) () :=
  actual_bad_count unchecked _ ⟨_, rfl⟩ (Or.inl (by decide))

theorem upper_only_allows_negative : IncorrectBitwiseShiftOfInteger (model maximumOnly negative) () :=
  actual_bad_count maximumOnly negative ⟨_, rfl⟩ (Or.inl (by decide))

theorem inclusive_width_allows_invalid : IncorrectBitwiseShiftOfInteger (model allowWidth equalWidth) () :=
  actual_bad_count allowWidth equalWidth ⟨_, rfl⟩ (Or.inr (by decide))

theorem negative_rejected : repaired negative = .error .negativeShift := rfl

theorem equal_width_rejected : repaired equalWidth = .error .overWidthShift := rfl

theorem over_width_rejected : repaired overWidth = .error .overWidthShift := rfl

theorem zero_width_rejected : repaired { request with width := 0 } = .error .invalidWidth := rfl

theorem excessive_width_rejected : repaired { request with width := 65 } = .error .invalidWidth := rfl

theorem negative_operand_rejected : repaired { request with operand := -1 } = .error .operandOutOfRange := rfl

theorem excessive_operand_rejected : repaired { request with operand := 256 } = .error .operandOutOfRange := rfl

theorem left_shift_exact : ∃ execution, repaired request = .executed execution ∧ execution.outcome = .value 6 :=
  ⟨_, rfl, rfl⟩

theorem right_shift_exact : ∃ execution, repaired { request with direction := .right } = .executed execution ∧
    execution.outcome = .value 1 := ⟨_, rfl, rfl⟩

theorem zero_count_usable : ∃ execution, repaired { request with amount := 0 } = .executed execution ∧
    execution.outcome = .value 3 := ⟨_, rfl, rfl⟩

theorem largest_valid_count_usable : ∃ execution, repaired { request with amount := 7 } = .executed execution ∧
    execution.outcome = .value 128 := ⟨_, rfl, rfl⟩

theorem single_bit_word_usable : ∃ execution,
    repaired { request with width := 1, operand := 1, amount := 0 } = .executed execution ∧ execution.outcome = .value 1 :=
  ⟨_, rfl, rfl⟩

theorem unsigned_left_wrap_is_defined : ∃ execution,
    repaired { request with operand := 255 } = .executed execution ∧ execution.outcome = .value 254 := ⟨_, rfl, rfl⟩

theorem unsigned_right_is_logical : ∃ execution,
    repaired { request with operand := 255, direction := .right } = .executed execution ∧ execution.outcome = .value 127 :=
  ⟨_, rfl, rfl⟩

theorem zero_operand_not_one_bit_width : ∃ execution,
    repaired { request with operand := 0, amount := 7 } = .executed execution ∧ execution.outcome = .value 0 :=
  ⟨_, rfl, rfl⟩

theorem undefined_has_no_default (execution) (performed : unchecked negative = .executed execution) :
    execution.outcome = .undefined := by
  cases performed
  rfl

theorem undefined_not_zero (execution) (performed : unchecked negative = .executed execution) :
    execution.outcome ≠ .value 0 := by
  rw [undefined_has_no_default execution performed]
  exact Outcome.noConfusion

theorem repaired_value_exact (request execution) (performed : repaired request = .executed execution) :
    ∃ valid : ValidCount request, execution.outcome = .value (definedValue request valid) :=
  repaired_execution performed

theorem repaired_result_bounded (request execution result)
    (performed : repaired request = .executed execution) (value : execution.outcome = .value result) :
    (unsignedRange request.width).Contains result := by
  rcases repaired_execution performed with ⟨valid, exactValue⟩
  have same := Outcome.value.inj (value.symm.trans exactValue)
  rw [same]
  exact definedValue_representable request valid

theorem rejected_invalid_count_no_execution :
    ¬ IncorrectBitwiseShiftOfInteger (model repaired negative) () := repaired_excludes negative

theorem zero_count_is_valid : ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with amount := 0 }) () :=
  actual_count_valid_excludes _ _ (by change 0 ≤ (0 : Int) ∧ 0 < (8 : Int); decide)

theorem amount_below_width_is_valid : ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with amount := 7 }) () :=
  actual_count_valid_excludes _ _ (by change 0 ≤ (7 : Int) ∧ 7 < (8 : Int); decide)

theorem invalid_width_not_an_integer_shift :
    ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with width := 0 }) () := rejected_not_executed rfl

theorem outside_scope_excludes :
    ¬ IncorrectBitwiseShiftOfInteger { model unchecked negative with inScope := fun _ => False } () := by
  rintro ⟨outside, _⟩
  exact outside

theorem unexecuted_invalid_count_excludes :
    ¬ IncorrectBitwiseShiftOfInteger { model unchecked negative with executed := fun _ _ _ _ => False } () := by
  rintro ⟨_, _, _, _, unexecuted, _⟩
  exact unexecuted

theorem negative_error_retained (history) :
    (execute repaired negative history).2 = history ++ [⟨40, .rejected .negativeShift⟩] := rfl

theorem overshift_error_retained (history) :
    (execute repaired equalWidth history).2 = history ++ [⟨40, .rejected .overWidthShift⟩] := rfl

theorem width_error_retained (history) :
    (execute repaired { request with width := 0 } history).2 = history ++ [⟨40, .rejected .invalidWidth⟩] := rfl

theorem operand_error_retained (history) :
    (execute repaired { request with operand := 256 } history).2 = history ++ [⟨40, .rejected .operandOutOfRange⟩] := rfl

theorem undefined_execution_retained (history) :
    (execute unchecked negative history).2 = history ++ [⟨40, .undefinedShift⟩] := rfl

abbrev observed : UnboundExecution := ⟨request, some (.value 6)⟩

theorem known_observation : ∃ execution, interpretObserved request (some observed) = .ok execution ∧
    execution.outcome = .value 6 := ⟨_, rfl, rfl⟩

theorem unknown_execution_refused : interpretObserved request none = .error .unknownExecution := rfl

theorem unknown_outcome_refused : interpretObserved request (some { observed with outcome := none }) = .error .unknownOutcome := rfl

theorem invalid_observed_operand_refused :
    interpretObserved { request with width := 0 } (some ⟨{ request with width := 0 }, some .undefined⟩) =
      .error .invalidOperand := rfl

theorem wrong_occurrence_refused :
    interpretObserved request (some { observed with request := { request with occurrence := 41 } }) = .error .requestMismatch := rfl

theorem wrong_width_refused :
    interpretObserved request (some { observed with request := { request with width := 16 } }) = .error .requestMismatch := rfl

theorem wrong_amount_refused :
    interpretObserved request (some { observed with request := { request with amount := 2 } }) = .error .requestMismatch := rfl

theorem wrong_direction_refused :
    interpretObserved request (some { observed with request := { request with direction := .right } }) = .error .requestMismatch := rfl

theorem unknown_observation_retained (history) :
    (observe request none history).2 = history ++ [(40, .error .unknownExecution)] := rfl

theorem unknown_outcome_retained (history) :
    (observe request (some { observed with outcome := none }) history).2 = history ++ [(40, .error .unknownOutcome)] := rfl

theorem mismatch_retained (history) :
    (observe request (some { observed with request := { request with width := 16 } }) history).2 =
      history ++ [(40, .error .requestMismatch)] := rfl

def executionContract (implementation : (r : Request) → List Audit → Result r × List Audit) : Prop :=
  ∀ request history,
  (implementation request history).2 = history ++ [⟨request.occurrence, (implementation request history).1.audit⟩] ∧
  ¬ CWE.IncorrectBitwiseShiftOfInteger (model (fun input => (implementation input history).1) request) () ∧
  (∀ execution, (implementation request history).1 = .executed execution →
    ∃ valid : ValidCount request,
      execution.outcome = .value (definedValue request valid) ∧
      (unsignedRange request.width).Contains (definedValue request valid)) ∧
  ((0 < request.width ∧ request.width ≤ maximumWidth) →
    (unsignedRange request.width).Contains request.operand →
    ∀ valid : ValidCount request, ∃ execution,
      (implementation request history).1 = .executed execution ∧
      execution.outcome = .value (definedValue request valid))

theorem repaired_executionContract : executionContract (execute repaired) := by
  intro request history
  refine ⟨rfl, repaired_excludes request, ?_, ?_⟩
  · intro execution performed
    rcases repaired_execution performed with ⟨valid, exactValue⟩
    exact ⟨valid, exactValue, definedValue_representable request valid⟩
  · exact repaired_executes_valid request

end CWE.IntegerShiftExamples
