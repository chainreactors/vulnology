import VulnologyExamples.SessionLogoutExamples

namespace VulnologyTests.Proofs.SessionLogoutExamples

theorem case_1465_client_only : (
CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.client_only_logout_is_defect

theorem case_1465_inactive_flag : (
CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout CWE.SessionProtocol.ignoreActive) false true 21
) :=
CWE.SessionLogoutExamples.inactive_flag_still_allows_readmission

theorem case_1465_checked_runtime : (
∀ creation created session before prior action, ¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model creation created session before prior action CWE.SessionProtocol.handle) false true session.id
) :=
CWE.SessionLogoutExamples.checked_runtime_no_1465

theorem case_1465_timeout_is_not_logout : (
CWE.ImproperSessionInvalidation (CWE.SessionExamples.invalidationModel CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.idle CWE.SessionProtocol.ignoreTimeout) false true 21 ∧ ¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.idle CWE.SessionProtocol.ignoreTimeout) false true 21
) :=
CWE.SessionLogoutExamples.timeout_defect_is_not_logout

theorem case_1465_revocation_is_not_logout : (
¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original ⟨21, 1, .revoke⟩ CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.explicit_revocation_is_not_logout

theorem case_1465_wrong_session : (
¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original ⟨22, 1, .logout⟩ CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.wrong_session_is_not_this_logout

theorem case_1465_same_clock_defect : (
CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original ⟨21, 0, .logout⟩ CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.same_clock_logout_can_fail

theorem case_1465_same_clock_protected : (
(CWE.SessionProtocol.handle (CWE.SessionProtocol.handle CWE.SessionExamples.started ⟨21, 0, .logout⟩) ⟨21, 0, .access⟩).protectedValue = 0
) :=
CWE.SessionLogoutExamples.same_clock_checked_logout_blocks_access

theorem case_1465_observation_history : (
∀ history, CWE.SessionProtocol.observe 21 none history = (.error .unknownState, history ++ [(21, .unknownState)])
) :=
CWE.SessionLogoutExamples.observation_failure_keeps_history

theorem case_1465_protected_arbitrary_traces : (
∀ (state : CWE.SessionProtocol.State) (session : CWE.SessionProtocol.Session) (moment : Nat) (trace : List CWE.SessionProtocol.Action) (final : CWE.SessionProtocol.State),
  state.current = some session → state.clock ≤ moment →
  (session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock) →
  TransitionSystem.Runs
    (fun before action after => CWE.SessionProtocol.Step CWE.SessionProtocol.establish CWE.SessionProtocol.handle before (.action action) after)
    (CWE.SessionProtocol.handle state ⟨session.id, moment, .logout⟩) trace final →
  final.current = some { session with active := false } ∧
  final.protectedValue = (CWE.SessionProtocol.handle state ⟨session.id, moment, .logout⟩).protectedValue ∧
  CWE.SessionProtocol.NoReadmission CWE.SessionProtocol.handle final session.id
) :=
CWE.SessionLogoutExamples.checked_logout_survives_trace

end VulnologyTests.Proofs.SessionLogoutExamples
