import VulnologyExamples.SessionCredentialExamples

namespace VulnologyTests.Proofs.SessionCredentialExamples

theorem case_1466_actual_change : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in changed.Changed
) :=
CWE.SessionCredentialExamples.actual_change

theorem case_1466_peer_authenticated : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in (SessionExamples.lifecycle peerLogin peer peerSession).AuthenticatedSession false 22 7
) :=
CWE.SessionCredentialExamples.peer_authenticated

theorem case_1466_initiating_session_only_is_defect : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ImproperSessionInvalidationAfterCredentialChange (view .initiatingOnly) false true 22
) :=
CWE.SessionCredentialExamples.initiating_session_only_is_defect

theorem case_1466_no_revocation_is_defect : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ImproperSessionInvalidationAfterCredentialChange (view .leaveSessions) false true 22
) :=
CWE.SessionCredentialExamples.no_revocation_is_defect

theorem case_1466_flag_without_enforcement_is_defect : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ImproperSessionInvalidationAfterCredentialChange (view .inactiveFlagOnly) false true 22
) :=
CWE.SessionCredentialExamples.flag_without_enforcement_is_defect

theorem case_1466_protected_no_defect : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ ImproperSessionInvalidationAfterCredentialChange (view .allSessions) false true 22
) :=
CWE.SessionCredentialExamples.protected_no_defect

theorem case_1466_both_own_sessions_revoked : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in (revoke .allSessions request first).current = some { SessionExamples.original with active := false } ∧
    (revoke .allSessions request peer).current = some { peerSession with active := false }
) :=
CWE.SessionCredentialExamples.both_own_sessions_revoked

theorem case_1466_unrelated_account_unchanged : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in revoke .allSessions request other = other
) :=
CWE.SessionCredentialExamples.unrelated_account_unchanged

theorem case_1466_peer_reenters_after_partial_revocation : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in (operate .initiatingOnly (revoke .initiatingOnly request peer) ⟨22, 2, .access⟩).protectedValue = 1
) :=
CWE.SessionCredentialExamples.peer_reenters_after_partial_revocation

theorem case_1466_protected_peer_denied : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in (operate .allSessions (revoke .allSessions request peer) ⟨22, 2, .access⟩).protectedValue = 0
) :=
CWE.SessionCredentialExamples.protected_peer_denied

theorem case_1466_flag_only_reenters : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in (operate .inactiveFlagOnly (revoke .inactiveFlagOnly request peer) ⟨22, 2, .access⟩).protectedValue = 1
) :=
CWE.SessionCredentialExamples.flag_only_reenters

theorem case_1466_failure_preserves_inventory : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions inventory { request with change := PasswordChangeExamples.request } =
      .completed (PasswordChangeProtocol.repaired PasswordChangeExamples.request) [first, peer, other]
) :=
CWE.SessionCredentialExamples.failure_preserves_inventory

theorem case_1466_same_value_is_not_change : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions inventory { request with change := { request.change with replacement := some 100 } } =
      .completed (PasswordChangeProtocol.repaired { request.change with replacement := some 100 })
        [first, peer, other]
) :=
CWE.SessionCredentialExamples.same_value_is_not_change

theorem case_1466_failed_change_is_not_1466 : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ ImproperSessionInvalidationAfterCredentialChange
    (requestView { request with change := PasswordChangeExamples.request }) false true 22
) :=
CWE.SessionCredentialExamples.failed_change_is_not_1466

theorem case_1466_unchanged_value_is_not_1466 : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ ImproperSessionInvalidationAfterCredentialChange
    (requestView { request with change := { request.change with replacement := some 100 } }) false true 22
) :=
CWE.SessionCredentialExamples.unchanged_value_is_not_1466

theorem case_1466_actual_username_change : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in usernameChange.Changed true 7
) :=
CWE.SessionCredentialExamples.actual_username_change

theorem case_1466_username_does_not_change_account_identity : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ usernameChange.Changed true 9
) :=
CWE.SessionCredentialExamples.username_does_not_change_account_identity

theorem case_1466_unknown_inventory_is_retained : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions none request = .rejected .unknownInventory none
) :=
CWE.SessionCredentialExamples.unknown_inventory_is_retained

theorem case_1466_duplicate_handle_is_rejected : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions (some [first, first]) request =
    .rejected .duplicateSession (some [first, first])
) :=
CWE.SessionCredentialExamples.duplicate_handle_is_rejected

theorem case_1466_missing_session_is_rejected : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions (some [initial]) request =
    .rejected .missingSession (some [initial])
) :=
CWE.SessionCredentialExamples.missing_session_is_rejected

theorem case_1466_regressed_clock_is_rejected : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions
    (some [{ first with clock := 2 }]) request =
      .rejected .clockRegression (some [{ first with clock := 2 }])
) :=
CWE.SessionCredentialExamples.regressed_clock_is_rejected

theorem case_1466_invalid_snapshot_is_rejected : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions
    (some [{ first with current := some { SessionExamples.original with lastActivity := 2 } }]) request =
      .rejected .invalidSnapshot
        (some [{ first with current := some { SessionExamples.original with lastActivity := 2 } }])
) :=
CWE.SessionCredentialExamples.invalid_snapshot_is_rejected

theorem case_1466_empty_known_inventory_allows_change : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in evaluate .allSessions (some []) request = .completed changed []
) :=
CWE.SessionCredentialExamples.empty_known_inventory_allows_change

theorem case_1466_all_current_sessions_protected : (
∀ lifecycle inventory request before session, ¬ CWE.ImproperSessionInvalidationAfterCredentialChange (CWE.SessionCredentialInterpretation.model lifecycle inventory request before session (CWE.SessionCredentialRuntime.evaluate .allSessions inventory request) (CWE.SessionCredentialRuntime.operate .allSessions)) false true session.id
) :=
CWE.SessionCredentialInterpretation.all_sessions_excludes_1466

theorem case_1466_arbitrary_post_change_actions : (
∀ (request : CWE.SessionCredentialRuntime.Request) (state : CWE.SessionProtocol.State) (session : CWE.SessionProtocol.Session) (trace : List CWE.SessionProtocol.Action) (final : CWE.SessionProtocol.State),
 state.current = some session → state.clock ≤ request.moment →
 (session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock) →
 session.identity = request.change.context.identity →
 TransitionSystem.Runs (fun before action after => CWE.SessionProtocol.Step CWE.SessionProtocol.establish CWE.SessionProtocol.handle before (.action action) after)
 (CWE.SessionCredentialRuntime.revoke .allSessions request state) trace final →
 final.current = some { session with active := false } ∧
 final.protectedValue = (CWE.SessionCredentialRuntime.revoke .allSessions request state).protectedValue ∧
 CWE.SessionProtocol.NoReadmission CWE.SessionProtocol.handle final session.id
) :=
CWE.SessionCredentialRuntime.revocation_survives_arbitrary_actions

theorem case_1466_prior_error_history : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ∀ history, execute .allSessions none request history = (.rejected .unknownInventory none, history ++ [⟨60, .rejected .unknownInventory⟩])
) :=
CWE.SessionCredentialExamples.prior_errors_retained

end VulnologyTests.Proofs.SessionCredentialExamples
