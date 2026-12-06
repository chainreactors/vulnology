import VulnologyExamples.AuthenticationPathExamples

namespace VulnologyTests.Proofs.AuthenticationPathExamples

theorem authentication_path_repaired : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath (paths repaired) request
) :=
CWE.AuthenticationPathExamples.repaired_excludes_alternate_path

theorem authentication_path_bypass : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.alternate_path_bypasses

theorem authentication_path_anonymous : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths alternate) { AuthenticationExamples.noEvidence with claim := none }
) :=
CWE.AuthenticationPathExamples.anonymous_alternate_bypasses

theorem authentication_path_primary_protected : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in alternate AuthenticationExamples.noEvidence 0 = (some false, false)
) :=
CWE.AuthenticationPathExamples.primary_correctly_requires_authentication

theorem authentication_path_both_broken : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths allMissing) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.both_paths_can_be_broken

theorem authentication_path_closed : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath (paths failClosed) request
) :=
CWE.AuthenticationPathExamples.fail_closed_excludes_bypass

theorem authentication_path_closed_missing_check : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in MissingCriticalAuthentication (AuthenticationExamples.critical (fun request => (failClosed request 1).1)) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.missing_closed_check_is_still_306

theorem authentication_path_bypass_missing_check : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in MissingCriticalAuthentication (AuthenticationExamples.critical (fun request => (alternate request 1).1)) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.bypass_has_missing_authentication

theorem authentication_path_unavailable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath (paths unavailable) request
) :=
CWE.AuthenticationPathExamples.unavailable_route_no_bypass

theorem authentication_path_public : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ¬ AlternateAuthenticationPath (paths alternate) { AuthenticationExamples.noEvidence with identityRequired := false, costly := false }
) :=
CWE.AuthenticationPathExamples.nonrequired_function_no_bypass

theorem authentication_path_not_alternate : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath { paths allMissing with available := fun _ path => path = 0 } request
) :=
CWE.AuthenticationPathExamples.primary_is_not_alternate

theorem authentication_path_distinct_function : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath distinctFunctions request
) :=
CWE.AuthenticationPathExamples.unrelated_function_not_bypass

theorem authentication_path_weak_not_missing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ∀ request, ¬ AlternateAuthenticationPath (paths weakAlternate) request
) :=
CWE.AuthenticationPathExamples.weak_alternate_not_missing_bypass

theorem authentication_path_weak_1390 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in WeakAuthentication (AuthenticationExamples.authentication (fun request => (weakAlternate request 1).1)) AuthenticationExamples.stale
) :=
CWE.AuthenticationPathExamples.weak_alternate_is_1390

theorem authentication_path_valid_session : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in repaired AuthenticationExamples.authentic 1 = (some true, true)
) :=
CWE.AuthenticationPathExamples.existing_authenticated_session_is_not_missing

theorem case_288_and_306_at_the_selected_entry : (
open CWE CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence ∧ MissingCriticalAuthentication (AuthenticationExamples.critical (fun request => (alternate request 1).1)) AuthenticationExamples.noEvidence
) :=
open CWE CWE.AuthenticationPathExamples in ⟨alternate_path_bypasses, bypass_has_missing_authentication⟩

theorem case_288_does_not_remove_the_primary_entry_check : (
open CWE CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence ∧ ¬ MissingCriticalAuthentication (AuthenticationExamples.critical (fun request => (alternate request 0).1)) AuthenticationExamples.noEvidence
) :=
open CWE CWE.AuthenticationPathExamples in by
  refine ⟨alternate_path_bypasses, ?_⟩
  rintro ⟨_, _, _, absent⟩
  cases absent

theorem case_288_available_entry_without_observed_arrival : (
open CWE CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence ∧ ¬ MissingCriticalAuthentication { AuthenticationExamples.critical (fun request => (alternate request 1).1) with authentication.reached := fun _ => False } AuthenticationExamples.noEvidence
) :=
open CWE CWE.AuthenticationPathExamples in by
  refine ⟨alternate_path_bypasses, ?_⟩
  rintro ⟨_, reached, _⟩
  exact reached

end VulnologyTests.Proofs.AuthenticationPathExamples
