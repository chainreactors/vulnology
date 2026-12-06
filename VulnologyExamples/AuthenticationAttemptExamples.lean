import Vulnology.CWE.AuthenticationAttemptProtocol
import Vulnology.CWE.AuthenticationProtocol

namespace CWE.AuthenticationAttemptExamples

open AuthenticationAttemptProtocol

abbrev policy : Policy := ⟨10, 2⟩
abbrev deny : Request Bool := ⟨7, 10, false⟩
abbrev accept : Request Bool := ⟨7, 10, true⟩
abbrev verify : Bool → Option Bool := some

abbrev restriction (policy : Policy) (state : AuthenticationAttemptProtocol.State) : AuthenticationAttemptRestriction Nat where
  events := state.events
  inScope := fun window => window.width = policy.width ∧ window.budget = policy.budget ∧ state.clock ≤ window.moment
  required := fun _ => True
  short := fun window => window.width = policy.width
  feasible := fun _ => True

theorem safe_excludes_307 (policy : Policy) (state : AuthenticationAttemptProtocol.State) (safe : Safe policy state)
    (probe : AuthenticationAttemptWindow Nat) : ¬ ImproperAuthenticationAttemptRestriction (restriction policy state) probe := by
  rintro ⟨⟨width, budget, later⟩, _, _, _, _, excessive⟩
  have bounded := safe.2 probe.key probe.moment later
  have same : window policy probe.key probe.moment = probe := by
    cases probe
    simp_all [window]
  rw [count, same, ← budget] at bounded
  exact Nat.not_lt_of_ge bounded excessive

theorem all_traces_exclude_307 (policy : Policy) (verify : Payload → Option Bool) {requests final}
    (run : TransitionSystem.Runs (Step policy verify) initial requests final) (probe : AuthenticationAttemptWindow Nat) :
    ¬ ImproperAuthenticationAttemptRestriction (restriction policy final) probe :=
  safe_excludes_307 policy final (all_finite_traces_safe policy verify run) probe

abbrev failedTwice : AuthenticationAttemptProtocol.State := repaired policy verify (repaired policy verify initial deny) deny

abbrev thrice : AuthenticationAttemptProtocol.State := repaired policy verify failedTwice deny

theorem third_failure_is_blocked : thrice.events.head? = some ⟨7, 10, .blocked⟩ := rfl

theorem blocked_not_counted : count policy thrice.events 7 10 = 2 := rfl

theorem failures_require_actual_execution : count policy [⟨7, 10, .blocked⟩, ⟨7, 10, .succeeded⟩] 7 10 = 0 := rfl

theorem distinct_key_isolated :
    (repaired policy verify failedTwice { deny with key := 9 }).events.head? = some ⟨9, 10, .failed⟩ := rfl

theorem success_does_not_reset_failures :
    count policy (repaired policy verify failedTwice accept).events 7 10 = 2 := rfl

theorem successful_authentication_recorded :
    (repaired policy verify initial accept).events.head? = some ⟨7, 10, .succeeded⟩ := rfl

theorem left_boundary_excluded : count policy [⟨7, 0, .failed⟩] 7 10 = 0 := rfl

theorem just_inside_left_boundary : count policy [⟨7, 1, .failed⟩] 7 10 = 1 := rfl

theorem right_boundary_included : count policy [⟨7, 10, .failed⟩] 7 10 = 1 := rfl

theorem future_events_excluded : count policy [⟨7, 11, .failed⟩] 7 10 = 0 := rfl

theorem window_expiry_allows_new_attempt :
    (repaired policy verify failedTwice { deny with moment := 20 }).events.head? = some ⟨7, 20, .failed⟩ := rfl

theorem regressing_clock_error_recorded :
    (repaired policy verify failedTwice { deny with moment := 9 }).events.head? = some ⟨7, 9, .error .clockRegression⟩ := rfl

theorem missing_verifier_error_recorded :
    (repaired policy (fun _ : Bool => none) initial deny).events.head? = some ⟨7, 10, .error .missingVerifier⟩ := rfl

theorem invalid_window_error_recorded :
    (repaired ⟨0, 2⟩ verify initial deny).events.head? = some ⟨7, 10, .error .invalidPolicy⟩ := rfl

theorem invalid_budget_error_recorded :
    (repaired ⟨10, 0⟩ verify initial deny).events.head? = some ⟨7, 10, .error .invalidPolicy⟩ := rfl

theorem recorded_history_is_preserved (policy : Policy) (verify : Payload → Option Bool) (state : AuthenticationAttemptProtocol.State) (request : Request Payload) :
    (repaired policy verify state request).events.tail = state.events := rfl

/-- A correct rejection on every trial still permits unlimited guessing if
there is no restriction. This is separate from authentication assurance. -/
def unrestricted (_policy : Policy) (verify : Payload → Option Bool) (state : AuthenticationAttemptProtocol.State) (request : Request Payload) : AuthenticationAttemptProtocol.State :=
  record state request (match verify request.payload with
    | none => .error .missingVerifier
    | some true => .succeeded
    | some false => .failed)

def offByOne (policy : Policy) (verify : Payload → Option Bool) (state : AuthenticationAttemptProtocol.State) (request : Request Payload) : AuthenticationAttemptProtocol.State :=
  record state request (if policy.width = 0 ∨ policy.budget = 0 then .error .invalidPolicy
    else if request.moment < state.clock then .error .clockRegression
    else if policy.budget < count policy state.events request.key request.moment then .blocked
    else match verify request.payload with
      | none => .error .missingVerifier
      | some true => .succeeded
      | some false => .failed)

def wrongKey (policy : Policy) (verify : Payload → Option Bool) (state : AuthenticationAttemptProtocol.State) (request : Request Payload) : AuthenticationAttemptProtocol.State :=
  record state request (if policy.width = 0 ∨ policy.budget = 0 then .error .invalidPolicy
    else if request.moment < state.clock then .error .clockRegression
    else if policy.budget ≤ count policy state.events (request.key + 1) request.moment then .blocked
    else match verify request.payload with
      | none => .error .missingVerifier
      | some true => .succeeded
      | some false => .failed)

abbrev excess (run : Policy → (Bool → Option Bool) → AuthenticationAttemptProtocol.State → Request Bool → AuthenticationAttemptProtocol.State) : AuthenticationAttemptProtocol.State :=
  run policy verify (run policy verify (run policy verify initial deny) deny) deny

abbrev probe : AuthenticationAttemptWindow Nat := window policy 7 10

theorem unrestricted_excess : ImproperAuthenticationAttemptRestriction (restriction policy (excess unrestricted)) probe := by
  exact ⟨⟨rfl, rfl, by decide⟩, trivial, trivial, rfl, by decide, by decide⟩

theorem off_by_one_excess : ImproperAuthenticationAttemptRestriction (restriction policy (excess offByOne)) probe := by
  exact ⟨⟨rfl, rfl, by decide⟩, trivial, trivial, rfl, by decide, by decide⟩

theorem wrong_key_excess : ImproperAuthenticationAttemptRestriction (restriction policy (excess wrongKey)) probe := by
  exact ⟨⟨rfl, rfl, by decide⟩, trivial, trivial, rfl, by decide, by decide⟩

theorem repaired_no_excess : ¬ ImproperAuthenticationAttemptRestriction (restriction policy thrice) probe := by
  exact boundedFailures_excludes_improperAuthenticationAttemptRestriction (by decide)

theorem expired_excess_not_307 :
    ¬ ImproperAuthenticationAttemptRestriction (restriction policy (excess unrestricted)) (window policy 7 20) := by
  exact boundedFailures_excludes_improperAuthenticationAttemptRestriction (by decide)

theorem no_required_restriction_not_307 (state probe) :
    ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with required := fun _ => False } probe :=
  fun h => h.2.1

theorem infeasible_window_not_307 (state probe) :
    ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with feasible := fun _ => False } probe :=
  fun h => h.2.2.1

theorem not_short_window_not_307 (state probe) :
    ¬ ImproperAuthenticationAttemptRestriction { restriction policy state with short := fun _ => False } probe :=
  fun h => h.2.2.2.1

abbrev credential : AuthenticationProtocol.Request :=
  ⟨some 7, 11, 13, some ⟨11, 7, 13, true⟩, true, false⟩

theorem credential_verifier_reused :
    (repaired policy AuthenticationProtocol.repaired initial ⟨7, 10, credential⟩).events.head? =
      some ⟨7, 10, .succeeded⟩ := rfl

theorem absent_credential_verifier_recorded :
    (repaired policy AuthenticationProtocol.unchecked initial ⟨7, 10, credential⟩).events.head? =
      some ⟨7, 10, .error .missingVerifier⟩ := rfl

end CWE.AuthenticationAttemptExamples
