import VulnologyExamples.IntegerShiftExamples

namespace VulnologyTests.Proofs.IntegerShiftExamples

theorem integer_shift_repaired_excludes : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ request, ¬ IncorrectBitwiseShiftOfInteger (model repaired request) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.repaired_excludes

theorem integer_shift_negative_executed : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model unchecked negative) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.negative_execution

theorem integer_shift_equal_width_executed : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model unchecked equalWidth) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.equal_width_execution

theorem integer_shift_over_width_executed : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model unchecked overWidth) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.over_width_execution

theorem integer_shift_negative_right_executed : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model unchecked { negative with direction := .right }) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.negative_right_execution

theorem integer_shift_upper_only_negative : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model maximumOnly negative) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.upper_only_allows_negative

theorem integer_shift_inclusive_width_invalid : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in IncorrectBitwiseShiftOfInteger (model allowWidth equalWidth) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.inclusive_width_allows_invalid

theorem integer_shift_negative_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired negative = .error .negativeShift
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.negative_rejected

theorem integer_shift_equal_width_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired equalWidth = .error .overWidthShift
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.equal_width_rejected

theorem integer_shift_over_width_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired overWidth = .error .overWidthShift
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.over_width_rejected

theorem integer_shift_zero_width_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired { request with width := 0 } = .error .invalidWidth
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.zero_width_rejected

theorem integer_shift_excess_width_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired { request with width := 65 } = .error .invalidWidth
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.excessive_width_rejected

theorem integer_shift_negative_operand_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired { request with operand := -1 } = .error .operandOutOfRange
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.negative_operand_rejected

theorem integer_shift_excess_operand_rejected : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in repaired { request with operand := 256 } = .error .operandOutOfRange
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.excessive_operand_rejected

theorem integer_shift_left_result : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired request = .executed execution ∧ execution.outcome = .value 6
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.left_shift_exact

theorem integer_shift_right_result : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with direction := .right } = .executed execution ∧ execution.outcome = .value 1
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.right_shift_exact

theorem integer_shift_zero_count_usable : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with amount := 0 } = .executed execution ∧ execution.outcome = .value 3
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.zero_count_usable

theorem integer_shift_largest_count_usable : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with amount := 7 } = .executed execution ∧ execution.outcome = .value 128
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.largest_valid_count_usable

theorem integer_shift_single_bit_word : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with width := 1, operand := 1, amount := 0 } = .executed execution ∧ execution.outcome = .value 1
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.single_bit_word_usable

theorem integer_shift_unsigned_left_wrap_defined : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with operand := 255 } = .executed execution ∧ execution.outcome = .value 254
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unsigned_left_wrap_is_defined

theorem integer_shift_unsigned_right_logical : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with operand := 255, direction := .right } = .executed execution ∧ execution.outcome = .value 127
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unsigned_right_is_logical

theorem integer_shift_zero_value_full_width : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, repaired { request with operand := 0, amount := 7 } = .executed execution ∧ execution.outcome = .value 0
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.zero_operand_not_one_bit_width

theorem integer_shift_undefined_no_default : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ execution, unchecked negative = .executed execution → execution.outcome = .undefined
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.undefined_has_no_default

theorem integer_shift_undefined_not_zero : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ execution, unchecked negative = .executed execution → execution.outcome ≠ .value 0
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.undefined_not_zero

theorem integer_shift_all_results_exact : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ request execution, repaired request = .executed execution → ∃ valid : ValidCount request, execution.outcome = .value (definedValue request valid)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.repaired_value_exact

theorem integer_shift_all_results_bounded : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ request execution result, repaired request = .executed execution → execution.outcome = .value result → (unsignedRange request.width).Contains result
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.repaired_result_bounded

theorem integer_shift_all_valid_operations_usable : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ request, (0 < request.width ∧ request.width ≤ maximumWidth) → (unsignedRange request.width).Contains request.operand → ∀ valid : ValidCount request, ∃ execution, repaired request = .executed execution ∧ execution.outcome = .value (definedValue request valid)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftProtocol.repaired_executes_valid

theorem integer_shift_rejected_not_executed : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model repaired negative) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.rejected_invalid_count_no_execution

theorem integer_shift_zero_count_valid : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with amount := 0 }) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.zero_count_is_valid

theorem integer_shift_below_width_valid : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with amount := 7 }) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.amount_below_width_is_valid

theorem integer_shift_invalid_width_not_actual_word : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model unchecked { request with width := 0 }) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.invalid_width_not_an_integer_shift

theorem integer_shift_outside_scope : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger { model unchecked negative with inScope := fun _ => False } ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.outside_scope_excludes

theorem integer_shift_unexecuted_invalid_count : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger { model unchecked negative with executed := fun _ _ _ _ => False } ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unexecuted_invalid_count_excludes

theorem integer_shift_negative_error_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (execute repaired negative history).2 = history ++ [⟨40, .rejected .negativeShift⟩]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.negative_error_retained

theorem integer_shift_overshift_error_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (execute repaired equalWidth history).2 = history ++ [⟨40, .rejected .overWidthShift⟩]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.overshift_error_retained

theorem integer_shift_width_error_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (execute repaired { request with width := 0 } history).2 = history ++ [⟨40, .rejected .invalidWidth⟩]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.width_error_retained

theorem integer_shift_operand_error_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (execute repaired { request with operand := 256 } history).2 = history ++ [⟨40, .rejected .operandOutOfRange⟩]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.operand_error_retained

theorem integer_shift_undefined_execution_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (execute unchecked negative history).2 = history ++ [⟨40, .undefinedShift⟩]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.undefined_execution_retained

theorem integer_shift_history_preserved : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ operation request history, List.IsPrefix history (execute operation request history).2
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftProtocol.execute_preserves_history

theorem integer_shift_known_observation : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, interpretObserved request (some observed) = .ok execution ∧ execution.outcome = .value 6
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.known_observation

theorem integer_shift_unknown_execution_refused : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request none = .error .unknownExecution
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unknown_execution_refused

theorem integer_shift_unknown_outcome_refused : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with outcome := none }) = .error .unknownOutcome
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unknown_outcome_refused

theorem integer_shift_invalid_observed_operand : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved { request with width := 0 } (some ⟨{ request with width := 0 }, some .undefined⟩) = .error .invalidOperand
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.invalid_observed_operand_refused

theorem integer_shift_wrong_occurrence : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with request := { request with occurrence := 41 } }) = .error .requestMismatch
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.wrong_occurrence_refused

theorem integer_shift_wrong_width : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with request := { request with width := 16 } }) = .error .requestMismatch
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.wrong_width_refused

theorem integer_shift_wrong_amount : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with request := { request with amount := 2 } }) = .error .requestMismatch
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.wrong_amount_refused

theorem integer_shift_wrong_direction : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with request := { request with direction := .right } }) = .error .requestMismatch
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.wrong_direction_refused

theorem integer_shift_unknown_observation_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (observe request none history).2 = history ++ [(40, .error .unknownExecution)]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unknown_observation_retained

theorem integer_shift_unknown_outcome_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (observe request (some { observed with outcome := none }) history).2 = history ++ [(40, .error .unknownOutcome)]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.unknown_outcome_retained

theorem integer_shift_mismatch_retained : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∀ history, (observe request (some { observed with request := { request with width := 16 } }) history).2 = history ++ [(40, .error .requestMismatch)]
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in CWE.IntegerShiftExamples.mismatch_retained

theorem integer_shift_known_undefined_not_unknown : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, interpretObserved negative (some ⟨negative, some .undefined⟩) = .ok execution ∧ execution.outcome = .undefined
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨_, rfl, rfl⟩

theorem integer_shift_wrong_observed_operand : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in interpretObserved request (some { observed with request := { request with operand := 4 } }) = .error .requestMismatch
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by rfl

theorem integer_shift_wrong_result_not_count_error : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model wrongValue request) () ∧ ∃ execution, wrongValue request = .executed execution ∧ execution.outcome = .value 0
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨actual_count_valid_excludes _ _ (by change 0 ≤ (1 : Int) ∧ 1 < (8 : Int); decide), ⟨_, rfl, rfl⟩⟩

end VulnologyTests.Proofs.IntegerShiftExamples
