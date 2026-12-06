import VulnologyExamples.IncorrectBufferLengthExamples

namespace VulnologyTests.Proofs.IncorrectBufferLengthExamples

theorem incorrect_buffer_length_actual_read_beyond_correct_length : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength longRead.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_read_beyond_correct_length

theorem incorrect_buffer_length_actual_write_beyond_correct_length : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength longWrite.model ()
) :=
CWE.IncorrectBufferLengthExamples.actual_write_beyond_correct_length

theorem incorrect_buffer_length_shifted_start_keeps_length_units : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength shifted.model ()
) :=
CWE.IncorrectBufferLengthExamples.shifted_start_keeps_length_units

theorem incorrect_buffer_length_any_byte_exceeds_empty_intent : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength emptyBuffer.model ()
) :=
CWE.IncorrectBufferLengthExamples.any_byte_exceeds_empty_intent

theorem incorrect_buffer_length_actual_length_defect_lifts_to_bounds : (
open CWE CWE.IncorrectBufferLengthExamples in ImproperBufferBounds longRead.access ()
) :=
CWE.IncorrectBufferLengthExamples.actual_length_defect_lifts_to_bounds

theorem incorrect_buffer_length_actual_iteration_is_removed_by_same_length_correction : (
open CWE CWE.IncorrectBufferLengthExamples in ∃ operation buffer traversal index intended,
      longRead.model.performs () operation buffer traversal index ∧
      longRead.model.approvedLength () operation buffer intended ∧
      index < traversal.length ∧ ¬ index < intended
) :=
CWE.IncorrectBufferLengthExamples.actual_iteration_is_removed_by_same_length_correction

theorem incorrect_buffer_length_exact_length_is_not_wrong : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength fits.model ()
) :=
CWE.IncorrectBufferLengthExamples.exact_length_is_not_wrong

theorem incorrect_buffer_length_incorrect_length_without_overrun_is_not_805 : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength wrongButFits.model ()
) :=
CWE.IncorrectBufferLengthExamples.incorrect_length_without_overrun_is_not_805

theorem incorrect_buffer_length_short_copy_does_not_add_accesses : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength shorter.model ()
) :=
CWE.IncorrectBufferLengthExamples.short_copy_does_not_add_accesses

theorem incorrect_buffer_length_earlier_prefix_does_not_claim_future_access : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength earlierPrefix.model ()
) :=
CWE.IncorrectBufferLengthExamples.earlier_prefix_does_not_claim_future_access

theorem incorrect_buffer_length_known_empty_observation_does_not_supply_access : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength noAccess.model ()
) :=
CWE.IncorrectBufferLengthExamples.known_empty_observation_does_not_supply_access

theorem incorrect_buffer_length_wrong_length_and_independent_overrun_are_insufficient : (
open CWE CWE.IncorrectBufferLengthExamples in ImproperBufferBounds independentBadStart.access () ∧
    independentBadStart.requested ≠ independentBadStart.intended ∧
    ¬ IncorrectBufferAccessLength independentBadStart.model ()
) :=
CWE.IncorrectBufferLengthExamples.wrong_length_and_independent_overrun_are_insufficient

theorem incorrect_buffer_length_causal_extra_access_can_coexist_with_another_address_defect : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength negativeStart.model () ∧
    ImproperBufferBounds correctedNegativeStart.access ()
) :=
CWE.IncorrectBufferLengthExamples.causal_extra_access_can_coexist_with_another_address_defect

theorem incorrect_buffer_length_another_operation_cannot_supply_correct_length : (
open CWE CWE.IncorrectBufferLengthExamples in ¬ IncorrectBufferAccessLength otherOperation ()
) :=
CWE.IncorrectBufferLengthExamples.another_operation_cannot_supply_correct_length

theorem incorrect_buffer_length_descending_extra_access_is_length_controlled : (
open CWE CWE.IncorrectBufferLengthExamples in IncorrectBufferAccessLength descending ()
) :=
CWE.IncorrectBufferLengthExamples.descending_extra_access_is_length_controlled

end VulnologyTests.Proofs.IncorrectBufferLengthExamples
