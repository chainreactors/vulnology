import Vulnology.CWE.LockoutProtocol
import VulnologyExamples.AuthenticationAttemptExamples

namespace CWE.LockoutExamples

open AuthenticationAttemptProtocol LockoutProtocol

abbrev strictPolicy : Policy := ⟨10, 1⟩
abbrev approved : Policy := ⟨10, 3⟩
abbrev victim : LockoutProtocol.Request := ⟨7, 7, 10, 11, 13, some ⟨11, 7, 13, true⟩⟩
abbrev attacker : LockoutProtocol.Request := { victim with actor := 9, credential := none }
abbrev unrelated : LockoutProtocol.Request := { attacker with account := 8 }

abbrev mechanism (candidate : Policy → History → LockoutProtocol.Request → History)
    (actual restored : Policy) : AccountLockout LockoutProtocol.Request LockoutProtocol.Request Nat where
  actual := actual
  repair := restored
  initial := initial
  run := candidate
  attempt := LockoutProtocol.Request.attempt
  actor := LockoutProtocol.Request.actor
  legitimate := fun actor account => actor = account
  authentic := authentic
  canSubmit := fun actor request => request.actor = actor ∧ (actor = request.account ∨ request.credential = none)
  easy := fun _ trace => trace.length ≤ 1 ∧ ∀ request ∈ trace, request.moment ≤ 10
  acceptable := Acceptable 10 1 3
  inScope := fun request => request = victim
  required := fun _ => True

abbrev locked : History := run strictPolicy initial attacker
abbrev guarded : History := run approved initial attacker

theorem valid_user_authentication : authentic victim := by decide
theorem attacker_has_no_valid_authentication : ¬ authentic attacker := by decide
theorem initially_usable : (run strictPolicy initial victim).events.head? = some ⟨7, 10, .succeeded⟩ := rfl
theorem attack_actually_fails : locked.events.head? = some ⟨7, 10, .failed⟩ := rfl
theorem same_account_locked : (run strictPolicy locked victim).events.head? = some ⟨7, 10, .blocked⟩ := rfl
theorem repaired_user_succeeds : (run approved guarded victim).events.head? = some ⟨7, 10, .succeeded⟩ := rfl

theorem overly_restrictive_lockout : OverlyRestrictiveAccountLockout (mechanism run strictPolicy approved) := by
  refine ⟨9, victim, [attacker], locked, guarded, rfl, trivial, rfl, ?_,
    valid_user_authentication, ⟨rfl, Or.inl rfl⟩, ?_, ?_, ?_, rfl,
    .cons rfl (.nil _), .cons rfl (.nil _), ?_, rfl, rfl⟩
  · decide
  · refine ⟨by decide, ⟨by decide, ?_⟩, ?_⟩
    · intro request member
      simpa using (List.mem_singleton.mp member ▸ Nat.le_refl 10)
    · intro request member
      have same := List.mem_singleton.mp member
      subst request
      exact ⟨rfl, rfl, ⟨rfl, Or.inr rfl⟩, attacker_has_no_valid_authentication⟩
  · decide
  · decide
  · decide

theorem approved_policy_no_645 : ¬ OverlyRestrictiveAccountLockout (mechanism run approved approved) :=
  acceptablePolicy_excludes_overlyRestrictiveAccountLockout (by decide)

theorem unchanged_policy_no_causal_repair (actual) :
    ¬ OverlyRestrictiveAccountLockout (mechanism run actual actual) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, unacceptable, accepted, _⟩
  exact unacceptable accepted

theorem unrelated_account_does_not_lock_victim :
    (run strictPolicy (run strictPolicy initial unrelated) victim).events.head? = some ⟨7, 10, .succeeded⟩ := rfl

theorem expired_lock_allows_victim :
    (run strictPolicy locked { victim with moment := 20 }).events.head? = some ⟨7, 20, .succeeded⟩ := rfl

theorem lock_still_active_just_before_expiry :
    (run strictPolicy locked { victim with moment := 19 }).events.head? = some ⟨7, 19, .blocked⟩ := rfl

theorem repaired_blocks_actual_bruteforce :
    (run approved (replay approved initial [attacker, attacker, attacker]) attacker).events.head? =
      some ⟨7, 10, .blocked⟩ := rfl

theorem repaired_failed_guesses_bounded :
    count approved (replay approved initial [attacker, attacker, attacker, attacker]).events 7 10 = 3 := rfl

theorem all_repaired_traces_restricted {trace final}
    (executed : TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final) : Safe approved final :=
  all_finite_traces_restricted approved executed

theorem repaired_excludes_307 {trace final}
    (executed : TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final)
    (probe : AuthenticationAttemptWindow Nat) :
    ¬ ImproperAuthenticationAttemptRestriction (AuthenticationAttemptExamples.restriction approved final) probe :=
  AuthenticationAttemptExamples.safe_excludes_307 approved final (all_repaired_traces_restricted executed) probe

theorem repaired_every_easy_trace_available {trace final}
    (executed : TransitionSystem.Runs (LockoutProtocol.Step approved) initial trace final)
    (cheap : trace.length ≤ 1) (ordered : final.clock ≤ victim.moment) :
    (run approved final victim).events.head? = some ⟨7, 10, .succeeded⟩ :=
  easy_trace_legitimate_available approved 1 executed cheap (by decide) (by decide) victim ordered valid_user_authentication

theorem attacker_inaccessible_no_645 : ¬ OverlyRestrictiveAccountLockout
    { mechanism run strictPolicy approved with canSubmit := fun actor request => actor = request.account } := by
  rintro ⟨actor, request, trace, _, _, _, _, _, unauthorized, _, _, attack, _⟩
  have nonempty : trace ≠ [] := attack.1
  cases trace with
  | nil => exact nonempty rfl
  | cons first rest =>
    have firstAttack := attack.2.2 first List.mem_cons_self
    exact unauthorized (firstAttack.2.2.1.trans firstAttack.2.1)

theorem wrong_legitimate_credential_no_645 : ¬ OverlyRestrictiveAccountLockout
    { mechanism run strictPolicy approved with inScope := fun request => request = { victim with credential := none } } := by
  rintro ⟨_, request, _, _, _, selected, _, _, _, valid, _⟩
  subst request
  have invalid : ¬ authentic { victim with credential := none } := by decide
  exact invalid valid

theorem scope_excluded_no_645 : ¬ OverlyRestrictiveAccountLockout
    { mechanism run strictPolicy approved with inScope := fun _ => False } := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

theorem not_required_no_645 : ¬ OverlyRestrictiveAccountLockout
    { mechanism run strictPolicy approved with required := fun _ => False } := by
  rintro ⟨_, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem invalid_policy_error_retained :
    (run ⟨0, 3⟩ initial attacker).events.head? = some ⟨7, 10, .error .invalidPolicy⟩ := rfl
theorem invalid_budget_error_retained :
    (run ⟨10, 0⟩ initial attacker).events.head? = some ⟨7, 10, .error .invalidPolicy⟩ := rfl
theorem clock_regression_error_retained :
    (run approved guarded { victim with moment := 9 }).events.head? = some ⟨7, 9, .error .clockRegression⟩ := rfl
theorem missing_verifier_error_retained :
    (AuthenticationAttemptProtocol.repaired approved (fun _ : LockoutProtocol.Request => none)
      initial attacker.attempt).events.head? = some ⟨7, 10, .error .missingVerifier⟩ := rfl
theorem failed_victim_is_failed_not_success :
    (run approved initial { victim with credential := none }).events.head? = some ⟨7, 10, .failed⟩ := rfl
theorem failed_user_not_blocked_without_history :
    (run strictPolicy initial { victim with credential := none }).events.head? ≠ some ⟨7, 10, .blocked⟩ := by decide

end CWE.LockoutExamples
