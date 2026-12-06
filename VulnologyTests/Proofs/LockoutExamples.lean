import VulnologyExamples.LockoutExamples

namespace VulnologyTests.Proofs.LockoutExamples

theorem lockout_valid_user_authentication : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in authentic victim
) :=
CWE.LockoutExamples.valid_user_authentication

theorem lockout_attacker_no_valid_authentication : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ authentic attacker
) :=
CWE.LockoutExamples.attacker_has_no_valid_authentication

theorem lockout_baseline_usable : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy initial victim).events.head? = some ⟨7, 10, .succeeded⟩
) :=
CWE.LockoutExamples.initially_usable

theorem lockout_attack_recorded : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in locked.events.head? = some ⟨7, 10, .failed⟩
) :=
CWE.LockoutExamples.attack_actually_fails

theorem lockout_same_account_blocked : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy locked victim).events.head? = some ⟨7, 10, .blocked⟩
) :=
CWE.LockoutExamples.same_account_locked

theorem lockout_repair_preserves_availability : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run approved guarded victim).events.head? = some ⟨7, 10, .succeeded⟩
) :=
CWE.LockoutExamples.repaired_user_succeeds

theorem lockout_too_easy_account_lockout : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in OverlyRestrictiveAccountLockout (mechanism run strictPolicy approved)
) :=
CWE.LockoutExamples.overly_restrictive_lockout

theorem lockout_approved_not_645 : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout (mechanism run approved approved)
) :=
CWE.LockoutExamples.approved_policy_no_645

theorem lockout_unchanged_policy_not_repair : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ actual, ¬ OverlyRestrictiveAccountLockout (mechanism run actual actual)
) :=
CWE.LockoutExamples.unchanged_policy_no_causal_repair

theorem lockout_unrelated_account : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy (run strictPolicy initial unrelated) victim).events.head? = some ⟨7, 10, .succeeded⟩
) :=
CWE.LockoutExamples.unrelated_account_does_not_lock_victim

theorem lockout_window_expiry : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy locked { victim with moment := 20 }).events.head? = some ⟨7, 20, .succeeded⟩
) :=
CWE.LockoutExamples.expired_lock_allows_victim

theorem lockout_before_window_expiry : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy locked { victim with moment := 19 }).events.head? = some ⟨7, 19, .blocked⟩
) :=
CWE.LockoutExamples.lock_still_active_just_before_expiry

theorem lockout_actual_bruteforce_blocked : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run approved (replay approved initial [attacker, attacker, attacker]) attacker).events.head? = some ⟨7, 10, .blocked⟩
) :=
CWE.LockoutExamples.repaired_blocks_actual_bruteforce

theorem lockout_actual_bruteforce_bound : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in count approved (replay approved initial [attacker, attacker, attacker, attacker]).events 7 10 = 3
) :=
CWE.LockoutExamples.repaired_failed_guesses_bounded

theorem lockout_all_traces_restricted : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ trace final, TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final → Safe approved final
) :=
@CWE.LockoutExamples.all_repaired_traces_restricted

theorem lockout_all_traces_not_307 : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ trace final, TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final → ∀ probe, ¬ ImproperAuthenticationAttemptRestriction (AuthenticationAttemptExamples.restriction approved final) probe
) :=
@CWE.LockoutExamples.repaired_excludes_307

theorem lockout_every_easy_trace_available : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ trace final, TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final → trace.length ≤ 1 → final.clock ≤ victim.moment → (run approved final victim).events.head? = some ⟨7, 10, .succeeded⟩
) :=
@CWE.LockoutExamples.repaired_every_easy_trace_available

theorem lockout_attacker_inaccessible : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout { mechanism run strictPolicy approved with canSubmit := fun actor request => actor = request.account }
) :=
CWE.LockoutExamples.attacker_inaccessible_no_645

theorem lockout_invalid_user_credential : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout { mechanism run strictPolicy approved with inScope := fun request => request = { victim with credential := none } }
) :=
CWE.LockoutExamples.wrong_legitimate_credential_no_645

theorem lockout_out_of_scope : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout { mechanism run strictPolicy approved with inScope := fun _ => False }
) :=
CWE.LockoutExamples.scope_excluded_no_645

theorem lockout_not_required : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout { mechanism run strictPolicy approved with required := fun _ => False }
) :=
CWE.LockoutExamples.not_required_no_645

theorem lockout_invalid_width_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run ⟨0, 3⟩ initial attacker).events.head? = some ⟨7, 10, .error .invalidPolicy⟩
) :=
CWE.LockoutExamples.invalid_policy_error_retained

theorem lockout_invalid_budget_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run ⟨10, 0⟩ initial attacker).events.head? = some ⟨7, 10, .error .invalidPolicy⟩
) :=
CWE.LockoutExamples.invalid_budget_error_retained

theorem lockout_regressing_clock_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run approved guarded { victim with moment := 9 }).events.head? = some ⟨7, 9, .error .clockRegression⟩
) :=
CWE.LockoutExamples.clock_regression_error_retained

theorem lockout_missing_verifier_error : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (AuthenticationAttemptProtocol.repaired approved (fun _ : LockoutProtocol.Request => none) initial attacker.attempt).events.head? = some ⟨7, 10, .error .missingVerifier⟩
) :=
CWE.LockoutExamples.missing_verifier_error_retained

theorem lockout_invalid_credential_failed : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run approved initial { victim with credential := none }).events.head? = some ⟨7, 10, .failed⟩
) :=
CWE.LockoutExamples.failed_victim_is_failed_not_success

theorem lockout_invalid_credential_not_blocked : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run strictPolicy initial { victim with credential := none }).events.head? ≠ some ⟨7, 10, .blocked⟩
) :=
CWE.LockoutExamples.failed_user_not_blocked_without_history

theorem lockout_arbitrary_easy_trace_available : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy easyLimit trace final, TransitionSystem.Runs (LockoutProtocol.Step policy) initial trace final → trace.length ≤ easyLimit → easyLimit < policy.budget → 0 < policy.width → ∀ request, final.clock ≤ request.moment → authentic request → (run policy final request).events.head? = some ⟨request.account, request.moment, .succeeded⟩
) :=
@CWE.LockoutProtocol.easy_trace_legitimate_available

theorem lockout_exact_history_length : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy state final trace, TransitionSystem.Runs (LockoutProtocol.Step policy) state trace final → final.events.length = state.events.length + trace.length
) :=
@CWE.LockoutProtocol.history_length

theorem lockout_history_clock_bound : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy state final trace, TransitionSystem.Runs (LockoutProtocol.Step policy) state trace final → ∀ moment, state.clock ≤ moment → (∀ request ∈ trace, request.moment ≤ moment) → final.clock ≤ moment
) :=
@CWE.LockoutProtocol.history_clock_bound

theorem lockout_all_error_history_retained : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy state request, (run policy state request).events.tail = state.events
) :=
CWE.LockoutProtocol.all_history_retained

theorem lockout_count_bounded_by_history : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy (state : History) account moment, count policy state.events account moment ≤ state.events.length
) :=
CWE.LockoutProtocol.count_le_history

theorem lockout_replay_is_real_trace : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ∀ policy state trace, TransitionSystem.Runs (LockoutProtocol.Step policy) state trace (replay policy state trace)
) :=
CWE.LockoutProtocol.replay_runs

end VulnologyTests.Proofs.LockoutExamples
