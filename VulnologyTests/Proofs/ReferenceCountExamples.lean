import VulnologyExamples.ReferenceCountExamples

namespace VulnologyTests.Proofs.ReferenceCountExamples

theorem reference_count_missing_increment : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate missingIncrement.model
) :=
CWE.ReferenceCountExamples.missing_increment

theorem reference_count_missing_decrement : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate missingDecrement.model
) :=
CWE.ReferenceCountExamples.missing_decrement

theorem reference_count_excessive_increment : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate excessiveIncrement.model
) :=
CWE.ReferenceCountExamples.excessive_increment

theorem reference_count_premature_zero : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate prematureZero.model
) :=
CWE.ReferenceCountExamples.premature_zero

theorem reference_count_negative_count : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate negativeCount.model
) :=
CWE.ReferenceCountExamples.negative_count

theorem reference_count_missing_update_has_resource_control_failure : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperResourceControl missingIncrement.model.protocol missingIncrement.model.initial
) :=
CWE.ReferenceCountExamples.missing_update_has_resource_control_failure

theorem reference_count_exact_update_is_safe : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ∀ before delta : Int, ¬ ImproperReferenceCountUpdate (observed before (before + delta) (before + delta)).model
) :=
CWE.ReferenceCountExamples.exact_update_is_safe

theorem reference_count_correct_increment : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate (observed 1 2 2).model
) :=
CWE.ReferenceCountExamples.correct_increment

theorem reference_count_correct_decrement : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate (observed 2 1 1).model
) :=
CWE.ReferenceCountExamples.correct_decrement

theorem reference_count_correct_batch : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate (observed 2 5 5).model
) :=
CWE.ReferenceCountExamples.correct_batch

theorem reference_count_weak_reference_can_leave_count_unchanged : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate (observed 2 2 2).model
) :=
CWE.ReferenceCountExamples.weak_reference_can_leave_count_unchanged

theorem reference_count_approved_pinned_count_is_not_error : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate (observed 255 255 255).model
) :=
CWE.ReferenceCountExamples.approved_pinned_count_is_not_error

theorem reference_count_unapproved_saturation_is_error : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate (observed 255 255 256).model
) :=
CWE.ReferenceCountExamples.unapproved_saturation_is_error

theorem reference_count_wrapped_reference_count_is_error : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate wrapped.model
) :=
CWE.ReferenceCountExamples.wrapped_reference_count_is_error

theorem reference_count_arithmetic_wrap_does_not_establish_reference_management : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate ordinaryCounter.model
) :=
CWE.ReferenceCountExamples.arithmetic_wrap_does_not_establish_reference_management

theorem reference_count_unexecuted_defect_is_not_actual_update : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate unexecuted.model
) :=
CWE.ReferenceCountExamples.unexecuted_defect_is_not_actual_update

theorem reference_count_outside_scope : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate outside.model
) :=
CWE.ReferenceCountExamples.outside_scope

theorem reference_count_other_lifetime_cannot_supply_accounting_event : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate otherLifetime.model
) :=
CWE.ReferenceCountExamples.other_lifetime_cannot_supply_accounting_event

theorem reference_count_unreachable_bad_step_exists : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in unreachable.protocol.step true () true ∧ unreachable.IncorrectAt true () true 1
) :=
CWE.ReferenceCountExamples.unreachable_bad_step_exists

theorem reference_count_unreachable_bad_step_is_not_executed : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ¬ ImproperReferenceCountUpdate unreachable
) :=
CWE.ReferenceCountExamples.unreachable_bad_step_is_not_executed

theorem reference_count_unrelated_parent_invariant_is_not_broken : (
open CWE CWE.ReferenceCounting CWE.ReferenceCountExamples in ImproperReferenceCountUpdate unrelatedControl ∧ ¬ ImproperResourceControl unrelatedControl.protocol unrelatedControl.initial
) :=
CWE.ReferenceCountExamples.unrelated_parent_invariant_is_not_broken

end VulnologyTests.Proofs.ReferenceCountExamples
