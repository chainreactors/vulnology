import VulnologyExamples.UninitializedPointerExamples

namespace VulnologyTests.Proofs.UninitializedPointerExamples

theorem uninitialized_pointer_actual_pointer_use : (
open CWE CWE.UninitializedPointerExamples in AccessOfUninitializedPointer raw.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.actual_pointer_use

theorem uninitialized_pointer_resource_relation_keeps_the_same_use : (
open CWE CWE.UninitializedPointerExamples in UseOfUninitializedResource raw.model ()
) :=
by exact CWE.UninitializedPointerExamples.resource_relation_keeps_the_same_use

theorem uninitialized_pointer_actual_use_needs_no_unreliable_result : (
open CWE CWE.UninitializedPointerExamples in AccessOfUninitializedPointer raw.model pointer () ∧ ¬ UseOfUninitializedVariable raw.model ()
) :=
by exact CWE.UninitializedPointerExamples.actual_use_needs_no_unreliable_result

theorem uninitialized_pointer_initialized_pointer_is_not_824 : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer initialized.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.initialized_pointer_is_not_824

theorem uninitialized_pointer_unknown_state_is_not_known_uninitialized : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer unknown.model pointer ()
) :=
by exact CWE.UninitializedPointerExamples.unknown_state_is_not_known_uninitialized

theorem uninitialized_pointer_integer_storage_does_not_become_pointer : (
open CWE CWE.UninitializedPointerExamples in UseOfUninitializedResource raw.model () ∧ ¬ AccessOfUninitializedPointer raw.model (fun _ => False) ()
) :=
by exact CWE.UninitializedPointerExamples.integer_storage_does_not_become_pointer

theorem uninitialized_pointer_another_lifetime_does_not_supply_pointer_identity : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer raw.model (fun resource => resource = (18, 23)) ()
) :=
by exact CWE.UninitializedPointerExamples.another_lifetime_does_not_supply_pointer_identity

theorem uninitialized_pointer_missing_initializer_without_use_is_not_824 : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer noUse pointer ()
) :=
by exact CWE.UninitializedPointerExamples.missing_initializer_without_use_is_not_824

theorem uninitialized_pointer_state_at_another_moment_does_not_supply_use : (
open CWE CWE.UninitializedPointerExamples in ¬ AccessOfUninitializedPointer otherMoment pointer ()
) :=
by exact CWE.UninitializedPointerExamples.state_at_another_moment_does_not_supply_use

end VulnologyTests.Proofs.UninitializedPointerExamples
