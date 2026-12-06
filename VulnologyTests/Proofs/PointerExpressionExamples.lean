import VulnologyExamples.PointerExpressionExamples

namespace VulnologyTests.Proofs.PointerExpressionExamples

theorem pointer_expression_all_checked_no_467 : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment request, ¬ SizeofPointerInsteadOfPointee (sizeModel repaired environment request) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_467

theorem pointer_expression_all_checked_no_468 : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment request, ¬ IncorrectPointerScaling (scaleModel repaired environment request) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_468

theorem pointer_expression_all_checked_no_469 : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment request, ¬ PointerSubtractionAcrossChunks (subtractionModel repaired environment request) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_469

theorem pointer_expression_actual_pointer_size : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment sizeRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in actual_pointer_size

theorem pointer_expression_accidental_equal_size : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in SizeofPointerInsteadOfPointee (sizeModel pointerSize environment ⟨24, .dataSize { word with stride := 8 }⟩) () ∧ run pointerSize environment ⟨24, .dataSize { word with stride := 8 }⟩ = .executed ⟨.sizeOfPointer { word with stride := 8 }, .value 8⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in accidental_equal_size

theorem pointer_expression_actual_wrong_units : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in IncorrectPointerScaling (scaleModel elementScaled environment advanceRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in wrong_byte_units

theorem pointer_expression_zero_units_still_wrong : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in IncorrectPointerScaling (scaleModel elementScaled environment ⟨25, .advanceBytes word 0⟩) () ∧ run elementScaled environment ⟨25, .advanceBytes word 0⟩ = .executed ⟨.advanced word 0 4, .value 0⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in zero_does_not_repair_units

theorem pointer_expression_actual_foreign_subtraction : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in PointerSubtractionAcrossChunks (subtractionModel foreignDifference environment distanceRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in actual_foreign_subtraction

theorem pointer_expression_non_size_subtraction : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ program environment request, ¬ PointerSubtractionAcrossChunks { subtractionModel program environment request with determinesSize := fun _ _ _ => False } ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in non_size_is_not_469

theorem pointer_expression_constant_no_operation : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ value environment request event outcome, ¬ Actual (.constant value) environment request event outcome
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in constant_no_operation

theorem pointer_expression_all_query_available : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment pointer occurrence, 0 < environment.pointerBytes → 0 < pointer.stride → run repaired environment ⟨occurrence, .dataSize pointer⟩ = .executed ⟨.sizeOfPointee pointer, .value (pointer.stride : Int)⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in query_available

theorem pointer_expression_all_byte_advance_available : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment pointer occurrence amount, 0 < environment.pointerBytes → Valid pointer → PositionValid pointer (pointer.offset + amount) → run repaired environment ⟨occurrence, .advanceBytes pointer amount⟩ = .executed ⟨.advanced pointer amount 1, .value (pointer.offset + amount)⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in advance_available

theorem pointer_expression_all_valid_subtraction_available : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ environment left right occurrence, 0 < environment.pointerBytes → (Valid left ∧ Valid right) → left.stride = right.stride → left.allocation = right.allocation → left.extent = right.extent → run repaired environment ⟨occurrence, .sizeFromPointers left right⟩ = .executed ⟨.subtracted left right, .value ((right.offset - left.offset) / (left.stride : Int))⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in subtraction_available

theorem pointer_expression_sizeof_does_not_dereference : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨31, .dataSize { word with offset := -1 }⟩ = .executed ⟨.sizeOfPointee { word with offset := -1 }, .value 4⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_unit_stride_not_wrong_scaling : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ¬ IncorrectPointerScaling (scaleModel elementScaled environment ⟨32, .advanceBytes { word with stride := 1 } 8⟩) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by apply intendedPointerScales_exclude_468; rintro pointer amount stride result ⟨outcome, actual, _⟩; cases actual; rfl

theorem pointer_expression_actual_scaled_position : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run elementScaled environment advanceRequest = .executed ⟨.advanced word 8 4, .value 32⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_actual_byte_position : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment advanceRequest = .executed ⟨.advanced word 8 1, .value 8⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_one_past_formation_available : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨33, .advanceBytes word 64⟩ = .executed ⟨.advanced word 64 1, .value 64⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_negative_outside_is_error : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨34, .advanceBytes word (-1)⟩ = .error .outsideAllocation
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_overrun_is_undefined : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run elementScaled environment ⟨35, .advanceBytes word 32⟩ = .executed ⟨.advanced word 32 4, .undefined⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_foreign_is_undefined : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run foreignDifference environment distanceRequest = .executed ⟨.subtracted word foreign, .undefined⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_foreign_is_rejected : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment distanceRequest = .error .foreignAllocation
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_same_instance_size : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨36, .sizeFromPointers word later⟩ = .executed ⟨.subtracted word later, .value 4⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_inconsistent_instance_error : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨37, .sizeFromPointers word { later with extent := 128 }⟩ = .error .inconsistentAllocation
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_bad_type_layout_error : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨38, .dataSize { word with stride := 0 }⟩ = .error .invalidPointeeSize
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_incompatible_strides_error : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨39, .sizeFromPointers word { later with stride := 8 }⟩ = .error .incompatibleStride
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by decide

theorem pointer_expression_unknown_environment_audited : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ operation history, execute operation none ⟨40, some (.dataSize word)⟩ history = (.error .unknownEnvironment, history ++ [⟨40, .rejected .unknownEnvironment⟩])
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by intro operation history; rfl

theorem pointer_expression_missing_action_audited : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ operation history, execute operation (some environment) ⟨41, none⟩ history = (.error .missingAction, history ++ [⟨41, .rejected .missingAction⟩])
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by intro operation history; rfl

theorem pointer_expression_all_audit_retained : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ∀ operation environment input history, (execute operation environment input history).2 = history ++ [⟨input.occurrence, auditOutcome (execute operation environment input history).1⟩]
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in execute_audit

end VulnologyTests.Proofs.PointerExpressionExamples
