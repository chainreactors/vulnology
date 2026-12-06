import Vulnology.CWE.SessionLogoutModel
import VulnologyExamples.SessionExamples
import Vulnology.CWE.SessionTraces

namespace CWE.SessionLogoutExamples

open SessionProtocol SessionExamples

/-- The attempt is derived from the actual invocation and its logical handle.
The complete existing invalidation adapter retains authentication, causal
order, server snapshots, independent obligations and future protected use. -/
abbrev model (creation : Login) (created : SessionProtocol.State) (session : Session)
    (before : SessionProtocol.State) (prior : Session) (action : Action)
    (operate : SessionProtocol.State → Action → SessionProtocol.State) :
    SessionLogoutInvalidation Bool Nat Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  invalidation := invalidationModel creation created session before prior action operate
  attempted := fun occurrence identity => occurrence = true ∧ identity = action.session ∧ action.command = .logout

theorem client_only_logout_is_defect : ImproperSessionInvalidationAfterLogout
    (model login started original started original logout clientOnlyLogout) false true 21 :=
  ⟨client_logout_is_not_termination, rfl, rfl, rfl⟩

theorem inactive_flag_still_allows_readmission : ImproperSessionInvalidationAfterLogout
    (model login started original started original logout ignoreActive) false true 21 :=
  ⟨inactive_flag_is_not_effective_termination, rfl, rfl, rfl⟩

theorem checked_runtime_no_1465 (creation created session before prior action) :
    ¬ ImproperSessionInvalidationAfterLogout
      (model creation created session before prior action handle) false true session.id :=
  fun defect => checked_runtime_no_1464 creation created session before prior action defect.1

theorem nonlogout_is_not_logout (creation created session before prior action operate)
    (different : action.command ≠ .logout) :
    ¬ ImproperSessionInvalidationAfterLogout
      (model creation created session before prior action operate) false true session.id :=
  noLogoutAttempt_excludes_improperLogoutInvalidation (fun attempted => different attempted.2.2)

theorem timeout_defect_is_not_logout : ImproperSessionInvalidation
    (invalidationModel login started original started original idle ignoreTimeout) false true 21 ∧
    ¬ ImproperSessionInvalidationAfterLogout
      (model login started original started original idle ignoreTimeout) false true 21 :=
  ⟨ignored_idle_expiration, nonlogout_is_not_logout _ _ _ _ _ _ _ (by decide)⟩

theorem explicit_revocation_is_not_logout : ¬ ImproperSessionInvalidationAfterLogout
    (model login started original started original ⟨21, 1, .revoke⟩ clientOnlyLogout) false true 21 :=
  nonlogout_is_not_logout _ _ _ _ _ _ _ (by decide)

theorem wrong_session_is_not_this_logout : ¬ ImproperSessionInvalidationAfterLogout
    (model login started original started original ⟨22, 1, .logout⟩ clientOnlyLogout) false true 21 :=
  fun defect => wrong_session_is_not_this_invalidation defect.1

theorem same_clock_logout_can_fail : ImproperSessionInvalidationAfterLogout
    (model login started original started original ⟨21, 0, .logout⟩ clientOnlyLogout) false true 21 := by
  refine ⟨⟨7, authenticated settings, rfl, trivial, rfl, (by change (0 : Nat) < 1; decide),
    ⟨rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, ⟨rfl, Or.inl rfl⟩⟩, ?_⟩, rfl, rfl, rfl⟩
  intro terminated
  have denied := terminated.2 0 (by decide)
  exact (by decide : (1 : Nat) ≠ 0) denied

theorem same_clock_checked_logout_blocks_access :
    (handle (handle started ⟨21, 0, .logout⟩) ⟨21, 0, .access⟩).protectedValue = 0 := rfl

/-- Reuse the existing handler trace proof: arbitrary finite combinations of
access, tick, logout, revocation and rejected requests cannot reactivate the
terminated session. Separate creation is outside this action-only relation. -/
theorem checked_logout_survives_trace (state : SessionProtocol.State) (session : Session)
    (moment : Nat) (trace : List Action) (final : SessionProtocol.State)
    (current : state.current = some session) (ordered : state.clock ≤ moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (execution : TransitionSystem.Runs
      (fun before action after => Step establish handle before (.action action) after)
      (handle state ⟨session.id, moment, .logout⟩) trace final) :
    final.current = some { session with active := false } ∧
      final.protectedValue = (handle state ⟨session.id, moment, .logout⟩).protectedValue ∧
      NoReadmission handle final session.id :=
  SessionTraces.required_termination_survives_trace state session ⟨session.id, moment, .logout⟩ trace final
    current ordered snapshot ⟨rfl, Or.inl rfl⟩ execution

theorem observation_failure_keeps_history (history) :
    observe 21 none history = (.error .unknownState, history ++ [(21, .unknownState)]) := rfl

end CWE.SessionLogoutExamples
