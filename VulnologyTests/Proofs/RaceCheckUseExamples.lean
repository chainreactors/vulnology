import VulnologyExamples.RaceCheckUseExamples

namespace VulnologyTests.Proofs.RaceCheckUseExamples

theorem race_target_replacement_is_toctou : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in TimeOfCheckUseRace (interpretation .unchecked) initial
) :=
by exact CWE.CheckUseExamples.target_replacement_is_toctou

theorem race_numeric_invalidation_is_toctou : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in TimeOfCheckUseRace (interpretation .unchecked) initial
) :=
by exact CWE.CheckUseExamples.numeric_invalidation_is_toctou

theorem race_checked_logical_designation_can_change_object : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (step .unchecked initial pathCheck).resolve .primary = .first ∧
    (execute .unchecked [pathCheck, replaceTarget, .use .primary] initial).uses =
      [⟨.primary, .second, some ownership⟩]
) :=
by exact CWE.CheckUseExamples.checked_logical_designation_can_change_object

theorem race_changed_but_still_valid : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in conclusion (execute .unchecked [numericCheck, .balance .first 2] initial) .primary balanceTicket ∧
    (execute .unchecked [numericCheck, .balance .first 2, .use .primary] initial).failure = none
) :=
by exact CWE.CheckUseExamples.changed_but_still_valid

theorem race_unrelated_change_does_not_invalidate : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in conclusion (execute .unchecked [pathCheck, .owner .second .user] initial) .primary ownership ∧
    (execute .unchecked [pathCheck, .owner .second .user, .use .primary] initial).uses =
      [⟨.primary, .first, some ownership⟩]
) :=
by exact CWE.CheckUseExamples.unrelated_change_does_not_invalidate

theorem race_recheck_rejects_exact_stale_use : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).error = some .staleCheck ∧
    (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).remaining = [.balance .first 9] ∧
    (perform .rechecked [pathCheck, replaceTarget, .use .primary, .balance .first 9] initial).state.uses = []
) :=
by exact CWE.CheckUseExamples.recheck_rejects_exact_stale_use

theorem race_no_check_is_an_error : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .unchecked [.use .primary, pathCheck] initial).error = some .missingCheck ∧
    (perform .unchecked [.use .primary, pathCheck] initial).remaining = [pathCheck] ∧
    (perform .unchecked [.use .primary, pathCheck] initial).state.trace =
      [(0, .use .primary, .error .missingCheck)]
) :=
by exact CWE.CheckUseExamples.no_check_is_an_error

theorem race_failed_check_halts_before_use : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).error = some .checkRejected ∧
    (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).state.uses = [] ∧
    (perform .unchecked [.check .secondary .ownedByUser, .use .secondary] initial).remaining = [.use .secondary]
) :=
by exact CWE.CheckUseExamples.failed_check_halts_before_use

theorem race_unrelated_ticket_is_not_a_check : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in (perform .unchecked [pathCheck, .use .secondary] initial).error = some .ticketMismatch ∧
    (perform .unchecked [pathCheck, .use .secondary] initial).state.ticket = some ownership ∧
    (perform .unchecked [pathCheck, .use .secondary] initial).state.uses = []
) :=
by exact CWE.CheckUseExamples.unrelated_ticket_is_not_a_check

theorem race_late_error_retains_effects_history_and_suffix : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial =
      ⟨execute .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9] initial,
        some .unsupportedPrimitive, [.balance .first 9]⟩ ∧
    (perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial).state.uses =
      [⟨.primary, .second, some ownership⟩] ∧
    (perform .unchecked [pathCheck, replaceTarget, .use .primary, .unsupported 9, .balance .first 9] initial).state.trace.length = 4
) :=
by exact CWE.CheckUseExamples.late_error_retains_effects_history_and_suffix

theorem race_rechecked_program_all_schedules_safe : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in ¬ TimeOfCheckUseRace (interpretation .rechecked) initial
) :=
by exact CWE.CheckUseExamples.rechecked_program_all_schedules_safe CWE.CheckUseExamples.initial

theorem race_atomic_program_all_schedules_safe : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in ¬ TimeOfCheckUseRace (interpretation .atomicOnly) initial
) :=
by exact CWE.CheckUseExamples.atomic_program_all_schedules_safe CWE.CheckUseExamples.initial

theorem race_check_use_all_prior_history : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples in ∀ (mode : CheckUseRuntime.Mode) (state : CheckUseRuntime.Machine) (event : CheckUseRuntime.Event), ∃ suffix, (step mode state event).trace = state.trace ++ suffix
) :=
by intro mode state event; exact CWE.CheckUseExamples.all_prior_history_preserved mode state event

end VulnologyTests.Proofs.RaceCheckUseExamples
