import VulnologyExamples.AuthenticationPrimaryBypassExamples

namespace VulnologyTests.Proofs.AuthenticationPrimaryBypassExamples

theorem primary_bypass_all_input_algorithm_sound : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, (mechanism run state).SoundAlgorithm ()
) :=
CWE.AuthenticationPrimaryBypassExamples.algorithm_sound

theorem primary_bypass_actual_calls_faithful : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ state, (mechanism implemented state).FaithfulCalls ()
) :=
CWE.AuthenticationPrimaryBypassExamples.implemented_calls_faithful

theorem primary_bypass_repaired_calls_faithful : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ state, (mechanism repaired state).FaithfulCalls ()
) :=
CWE.AuthenticationPrimaryBypassExamples.repaired_calls_faithful

theorem primary_bypass_skipped_calls_faithful : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ state, (mechanism skipAfterOverflow state).FaithfulCalls ()
) :=
CWE.AuthenticationPrimaryBypassExamples.skipped_calls_faithful

theorem primary_bypass_sound_algorithm_not_303 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ IncorrectAuthenticationAlgorithm algorithm ()
) :=
CWE.AuthenticationPrimaryBypassExamples.algorithm_is_not_303

theorem primary_bypass_anonymous_admission : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in admission (implemented anonymous overflow) = .ok true
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_admitted_by_adjacent_write

theorem primary_bypass_anonymous_verifier_rejection : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in (implemented anonymous overflow).authentication.check = some false
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_algorithm_rejected

theorem primary_bypass_anonymous_no_established_identity : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in (implemented anonymous overflow).authentication.established = none
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_does_not_establish_identity

theorem primary_bypass_repair_records_bounds_error : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in (implemented anonymous (repair .copyBoundary overflow)).copied = .error (.bounds 2 1)
) :=
CWE.AuthenticationPrimaryBypassExamples.restored_primary_has_explicit_bounds_error

theorem primary_bypass_anonymous_primary_witness : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in AuthenticationBypassByPrimaryWeakness (mechanism implemented overflow) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_primary_bypass

theorem primary_bypass_primary_redirect_skips_verifier : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in AuthenticationBypassByPrimaryWeakness (mechanism skipAfterOverflow overflow) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.verifier_skip_from_primary_is_305

theorem primary_bypass_skip_recorded : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in (skipAfterOverflow anonymous overflow).evaluated = none ∧ (skipAfterOverflow anonymous overflow).authentication.check = none
) :=
CWE.AuthenticationPrimaryBypassExamples.skipped_verifier_is_recorded

theorem primary_bypass_anonymous_not_spoofing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationSpoofing (mechanism implemented overflow).execution ((), anonymous)
) :=
CWE.AuthenticationPrimaryBypassExamples.anonymous_bypass_is_not_spoofing

theorem primary_bypass_sound_check_still_bypassed : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in (mechanism implemented overflow).execution.authentication.CheckSufficient ((), anonymous)
) :=
CWE.AuthenticationPrimaryBypassExamples.sound_rejection_can_coexist_with_primary_bypass

theorem primary_bypass_repaired_admission_supported : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ attempt state, admission (repaired attempt state) = .ok true → valid attempt.request
) :=
CWE.AuthenticationPrimaryBypassExamples.repaired_admission_supported

theorem primary_bypass_repaired_rejects_unsupported : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ attempt state, ¬ valid attempt.request → admission (repaired attempt state) ≠ .ok true
) :=
CWE.AuthenticationPrimaryBypassExamples.repaired_rejects_unsupported

theorem primary_bypass_repaired_excludes_305 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ state, ¬ AuthenticationBypassByPrimaryWeakness (mechanism repaired state) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.repaired_excludes_primary_bypass

theorem primary_bypass_primary_absent : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ state : CopyState, ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented { state with checked := true }) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.checked_state_has_no_primary

theorem primary_bypass_ineffective_repair : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness { mechanism implemented overflow with repair := fun _ state => state } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.ineffective_primary_repair_not_305

theorem primary_bypass_unrelated_repair : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness { mechanism implemented overflow with preserves := fun _ _ _ => False } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.unrelated_repair_not_305

theorem primary_bypass_coincidence_not_causality : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness (mechanism (fun attempt _ => implemented attempt overflow) overflow) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.cooccurrence_without_causality_not_305

theorem primary_bypass_out_of_scope : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with algorithm := { algorithm with inScope := fun _ => False } } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.out_of_scope_not_305

theorem primary_bypass_not_required : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with algorithm := { algorithm with required := fun _ => False } } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.authentication_not_required_not_305

theorem primary_bypass_unreachable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with execution := { (mechanism run state).execution with feasible := fun _ => False } } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.unreachable_not_305

theorem primary_bypass_material_unavailable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with execution := { (mechanism run state).execution with canPresent := fun _ _ _ => False } } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.unavailable_material_not_305

theorem primary_bypass_unsound_algorithm : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ run state, ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with algorithm := weakAlgorithm } ()
) :=
CWE.AuthenticationPrimaryBypassExamples.weak_algorithm_not_305

theorem primary_bypass_current_input_sound_not_full_sound : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in Decision.Sound (valid anonymous.request) (AuthenticationProtocol.subjectOnly anonymous.request)
) :=
CWE.AuthenticationPrimaryBypassExamples.weak_algorithm_is_sound_at_anonymous_request

theorem primary_bypass_exact_capacity : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in admission (repaired ⟨AuthenticationExamples.authentic, 7, [], true⟩ ⟨2, [0, 1], false⟩) = .ok true
) :=
CWE.AuthenticationPrimaryBypassExamples.exact_capacity_is_not_overflow

theorem primary_bypass_outside_allocation_error : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in admission (implemented anonymous ⟨1, [0, 1, 9], false⟩) = .error (.outsideAllocation 2 1)
) :=
CWE.AuthenticationPrimaryBypassExamples.write_beyond_allocation_has_explicit_error

theorem primary_bypass_non_admitting_overflow : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented ⟨1, [0, 0], false⟩) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.overflow_rejecting_value_not_305

theorem primary_bypass_outside_allocation_not_bypass : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented ⟨1, [0, 1, 9], false⟩) ()
) :=
CWE.AuthenticationPrimaryBypassExamples.beyond_allocation_error_not_305

theorem primary_bypass_copy_gate_preservation : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ memory offset payload, offset + payload.length ≤ memory.data.length → ∃ updated, copy memory offset payload = .ok updated ∧ updated.gate = memory.gate
) :=
CWE.AuthenticationPrimaryBypassProtocol.copy_preserves_gate

theorem primary_bypass_bounded_availability : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol CWE.AuthenticationPrimaryBypassExamples in ∀ attempt state, state.payload.length ≤ state.capacity → admission (repaired attempt state) = .ok (decide (valid attempt.request))
) :=
CWE.AuthenticationPrimaryBypassProtocol.bounded_repaired_admission

end VulnologyTests.Proofs.AuthenticationPrimaryBypassExamples
