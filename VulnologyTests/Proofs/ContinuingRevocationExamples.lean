import VulnologyExamples.ContinuingRevocationExamples

namespace VulnologyTests.Proofs.ContinuingRevocationExamples

theorem continuing_revocation_repaired_current_check : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request, (model repaired request).revocation.validation.validation.Correct .action
) :=
CWE.ContinuingRevocationExamples.repaired_current_correct

theorem continuing_revocation_repaired_enforces : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request, (model repaired request).executed .action → (model repaired request).revocation.site.check .action = some true
) :=
CWE.ContinuingRevocationExamples.repaired_enforces

theorem continuing_revocation_repaired_missing : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request, ¬ MissingPostInitialRevocationCheck (model repaired request) .initial .action
) :=
CWE.ContinuingRevocationExamples.repaired_excludes_missing

theorem continuing_revocation_repaired_execution : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request, ¬ PostInitialRevocationExecution (model repaired request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.repaired_excludes_execution

theorem continuing_revocation_cached_missing : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingPostInitialRevocationCheck (model cached scenario) .initial .action
) :=
CWE.ContinuingRevocationExamples.cached_missing

theorem continuing_revocation_cached_execution : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingRevocationCheckAfterRevocationExecution (model cached scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.cached_execution

theorem continuing_revocation_old_snapshot : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingRevocationCheckAfterRevocationExecution (model oldSnapshot scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.old_snapshot_is_missing

theorem continuing_revocation_wrong_certificate : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingRevocationCheckAfterRevocationExecution (model wrongCertificate scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.wrong_certificate_is_missing

theorem continuing_revocation_wrong_issuer : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingRevocationCheckAfterRevocationExecution (model otherIssuer scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.same_serial_wrong_issuer_is_missing

theorem continuing_revocation_recheck_denies : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in (repaired scenario).admitted = false
) :=
CWE.ContinuingRevocationExamples.recheck_rejects_revoked

theorem continuing_revocation_ignored_recheck_executes : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in PostInitialRevocationExecution (model ignoredRejection scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.ignored_recheck_is_still_execution

theorem continuing_revocation_ignored_recheck_not_missing : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ MissingPostInitialRevocationCheck (model ignoredRejection scenario) .initial .action
) :=
CWE.ContinuingRevocationExamples.ignored_recheck_not_missing

theorem continuing_revocation_blocked_defect : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in MissingPostInitialRevocationCheck (model blocked scenario) .initial .action ∧ ¬ PostInitialRevocationExecution (model blocked scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.blocked_defect_without_execution

theorem continuing_revocation_different_certificate : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, (model run request).revocation.certificate .initial ≠ (model run request).revocation.certificate .action → ¬ MissingPostInitialRevocationCheck (model run request) .initial .action
) :=
CWE.ContinuingRevocationExamples.different_certificate_excludes

theorem continuing_revocation_unrelated_session : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, request.initialSession ≠ request.currentSession → ¬ MissingPostInitialRevocationCheck (model run request) .initial .action
) :=
CWE.ContinuingRevocationExamples.unrelated_session_excludes

theorem continuing_revocation_no_initial_check : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, (run request).initialCheck = none → ¬ MissingPostInitialRevocationCheck (model run request) .initial .action
) :=
CWE.ContinuingRevocationExamples.no_initial_check_excludes

theorem continuing_revocation_ordinary_operation : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, request.privileged = false → ¬ MissingPostInitialRevocationCheck (model run request) .initial .action
) :=
CWE.ContinuingRevocationExamples.action_not_privileged_excludes

theorem continuing_revocation_not_executed : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, (run request).protectedAfter = request.protectedBefore → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.not_executed_excludes

theorem continuing_revocation_not_revoked : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, CertificateProtocol.status request.currentSnapshot request.currentSnapshot.leaf ≠ .revoked → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.certificate_not_revoked_excludes

theorem continuing_revocation_revoked_after_action : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, request.currentSnapshot.now < request.revocationSnapshot.now → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.revocation_after_action_excludes

theorem continuing_revocation_already_revoked : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, CertificateProtocol.status request.initialSnapshot request.initialSnapshot.leaf = .revoked → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.already_revoked_initially_excludes

theorem continuing_revocation_refreshed_view_performed : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request verdict, ¬ MissingPostInitialRevocationCheck (model (fun request => fromCurrentView request verdict) request) .initial .action
) :=
CWE.ContinuingRevocationExamples.current_view_verdict_is_checked

theorem continuing_revocation_correct_refreshed_view : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request verdict, Decision.Agrees (CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf) verdict → ¬ PostInitialRevocationExecution (model (fun request => fromCurrentView request verdict) request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.correct_refreshed_view_excludes_execution

theorem continuing_revocation_revoked_certificate_matches : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, request.revocationSnapshot.leaf ≠ request.currentSnapshot.leaf → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.revoked_certificate_must_match

theorem continuing_revocation_revocation_before_initial : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ run request, request.revocationSnapshot.now ≤ request.initialSnapshot.now → ¬ PostInitialRevocationExecution (model run request) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.revocation_not_later_excludes

theorem continuing_revocation_effective_at_action : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in PostInitialRevocationExecution (model cached { scenario with revocationSnapshot := currentSnapshot }) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.effective_at_action_time_still_execution

theorem continuing_revocation_unknown_policy_known_revoked : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in (repaired { scenario with currentSnapshot := { currentSnapshot with allowUnknown := true } }).admitted = false
) :=
CWE.ContinuingRevocationExamples.allowing_unknown_does_not_allow_known_revocation

theorem continuing_revocation_unknown_strict : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in (repaired { scenario with currentSnapshot := { currentSnapshot with revoked := [], revocationComplete := false } }).admitted = false
) :=
CWE.ContinuingRevocationExamples.incomplete_unknown_strictly_denied

theorem continuing_revocation_good_allows : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in (repaired { scenario with currentSnapshot := { currentSnapshot with revoked := [] } }).admitted = true
) :=
CWE.ContinuingRevocationExamples.current_not_revoked_allows_valid_operation

theorem continuing_revocation_relabelled_executes : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in PostInitialRevocationExecution (model relabelledCache scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.relabelled_old_verdict_still_executes

theorem continuing_revocation_effect_with_denial_report : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in PostInitialRevocationExecution (model (fun request => { cached request with admitted := false }) scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.effect_despite_denial_report_is_execution

theorem continuing_revocation_denied_preserves_state : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ∀ request, (repaired request).admitted = false → (repaired request).protectedAfter = request.protectedBefore
) :=
CWE.ContinuingRevocationExamples.denied_preserves_protected_state

theorem continuing_revocation_permission_no_effect : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ PostInitialRevocationExecution (model (fun request => { cached request with protectedAfter := request.protectedBefore }) scenario) .initial .revoked .action
) :=
CWE.ContinuingRevocationExamples.permission_without_effect_not_execution

theorem continuing_revocation_relabelled_incorrect : (
open CWE CWE.ContinuingRevocationProtocol CWE.ContinuingRevocationExamples in ¬ (model relabelledCache scenario).revocation.validation.validation.Correct .action
) :=
CWE.ContinuingRevocationExamples.relabelled_check_is_incorrect

end VulnologyTests.Proofs.ContinuingRevocationExamples
