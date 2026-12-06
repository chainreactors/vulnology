import VulnologyExamples.AuthenticationAttemptExamples

namespace VulnologyTests.Proofs.AuthenticationAttemptExamples

theorem attempts_trace_safety : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ∀ (Payload : Type) policy (verify : Payload → Option Bool) requests final, TransitionSystem.Runs (Step policy verify) initial requests final → Safe policy final
) :=
by intro Payload policy verify requests final run; exact CWE.AuthenticationAttemptProtocol.all_finite_traces_safe policy verify run

theorem attempts_all_traces_no_307 : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ∀ (Payload : Type) policy (verify : Payload → Option Bool) requests final, TransitionSystem.Runs (Step policy verify) initial requests final → ∀ probe, ¬ ImproperAuthenticationAttemptRestriction (restriction policy final) probe
) :=
by intro Payload policy verify requests final run probe; exact CWE.AuthenticationAttemptExamples.all_traces_exclude_307 policy verify run probe

theorem attempts_third_blocked : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in thrice.events.head? = some ⟨7, 10, .blocked⟩
) :=
CWE.AuthenticationAttemptExamples.third_failure_is_blocked

theorem attempts_blocked_not_counted : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy thrice.events 7 10 = 2
) :=
CWE.AuthenticationAttemptExamples.blocked_not_counted

theorem attempts_only_failed : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy [⟨7, 10, .blocked⟩, ⟨7, 10, .succeeded⟩] 7 10 = 0
) :=
CWE.AuthenticationAttemptExamples.failures_require_actual_execution

theorem attempts_key_isolation : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy verify failedTwice { deny with key := 9 }).events.head? = some ⟨9, 10, .failed⟩
) :=
CWE.AuthenticationAttemptExamples.distinct_key_isolated

theorem attempts_success_not_reset : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy (repaired policy verify failedTwice accept).events 7 10 = 2
) :=
CWE.AuthenticationAttemptExamples.success_does_not_reset_failures

theorem attempts_success_recorded : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy verify initial accept).events.head? = some ⟨7, 10, .succeeded⟩
) :=
CWE.AuthenticationAttemptExamples.successful_authentication_recorded

theorem attempts_left_boundary : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy [⟨7, 0, .failed⟩] 7 10 = 0
) :=
CWE.AuthenticationAttemptExamples.left_boundary_excluded

theorem attempts_inside_boundary : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy [⟨7, 1, .failed⟩] 7 10 = 1
) :=
CWE.AuthenticationAttemptExamples.just_inside_left_boundary

theorem attempts_right_boundary : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy [⟨7, 10, .failed⟩] 7 10 = 1
) :=
CWE.AuthenticationAttemptExamples.right_boundary_included

theorem attempts_future_excluded : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in count policy [⟨7, 11, .failed⟩] 7 10 = 0
) :=
CWE.AuthenticationAttemptExamples.future_events_excluded

theorem attempts_expiry : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy verify failedTwice { deny with moment := 20 }).events.head? = some ⟨7, 20, .failed⟩
) :=
CWE.AuthenticationAttemptExamples.window_expiry_allows_new_attempt

theorem attempts_clock_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy verify failedTwice { deny with moment := 9 }).events.head? = some ⟨7, 9, .error .clockRegression⟩
) :=
CWE.AuthenticationAttemptExamples.regressing_clock_error_recorded

theorem attempts_missing_verifier_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy (fun _ : Bool => none) initial deny).events.head? = some ⟨7, 10, .error .missingVerifier⟩
) :=
CWE.AuthenticationAttemptExamples.missing_verifier_error_recorded

theorem attempts_invalid_window_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired ⟨0, 2⟩ verify initial deny).events.head? = some ⟨7, 10, .error .invalidPolicy⟩
) :=
CWE.AuthenticationAttemptExamples.invalid_window_error_recorded

theorem attempts_invalid_budget_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired ⟨10, 0⟩ verify initial deny).events.head? = some ⟨7, 10, .error .invalidPolicy⟩
) :=
CWE.AuthenticationAttemptExamples.invalid_budget_error_recorded

theorem attempts_history_preserved : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ∀ (Payload : Type) policy (verify : Payload → Option Bool) state request, (repaired policy verify state request).events.tail = state.events
) :=
by intro Payload policy verify state request; exact CWE.AuthenticationAttemptExamples.recorded_history_is_preserved policy verify state request

theorem attempts_unrestricted : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ImproperAuthenticationAttemptRestriction (restriction policy (excess unrestricted)) probe
) :=
CWE.AuthenticationAttemptExamples.unrestricted_excess

theorem attempts_off_by_one : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ImproperAuthenticationAttemptRestriction (restriction policy (excess offByOne)) probe
) :=
CWE.AuthenticationAttemptExamples.off_by_one_excess

theorem attempts_wrong_key : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ImproperAuthenticationAttemptRestriction (restriction policy (excess wrongKey)) probe
) :=
CWE.AuthenticationAttemptExamples.wrong_key_excess

theorem attempts_repaired_no_excess : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ¬ ImproperAuthenticationAttemptRestriction (restriction policy thrice) probe
) :=
CWE.AuthenticationAttemptExamples.repaired_no_excess

theorem attempts_old_excess_not_current : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ¬ ImproperAuthenticationAttemptRestriction (restriction policy (excess unrestricted)) (window policy 7 20)
) :=
CWE.AuthenticationAttemptExamples.expired_excess_not_307

theorem attempts_not_required : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ∀ state probe, ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with required := fun _ => False } probe
) :=
CWE.AuthenticationAttemptExamples.no_required_restriction_not_307

theorem attempts_infeasible : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ∀ state probe, ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with feasible := fun _ => False } probe
) :=
CWE.AuthenticationAttemptExamples.infeasible_window_not_307

theorem attempts_credential_verifier : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy AuthenticationProtocol.repaired initial ⟨7, 10, credential⟩).events.head? = some ⟨7, 10, .succeeded⟩
) :=
CWE.AuthenticationAttemptExamples.credential_verifier_reused

theorem attempts_absent_credential_verifier : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy AuthenticationProtocol.unchecked initial ⟨7, 10, credential⟩).events.head? = some ⟨7, 10, .error .missingVerifier⟩
) :=
CWE.AuthenticationAttemptExamples.absent_credential_verifier_recorded

theorem attempts_not_short : (
open CWE CWE.AuthenticationAttemptExamples in ∀ state probe, ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with short := fun _ => False } probe
) :=
CWE.AuthenticationAttemptExamples.not_short_window_not_307

end VulnologyTests.Proofs.AuthenticationAttemptExamples
