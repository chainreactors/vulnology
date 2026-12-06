import VulnologyExamples.AuthenticationNameExamples

namespace VulnologyTests.Proofs.AuthenticationNameExamples

theorem authentication_name_repaired_sufficient : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request name, (authentication repaired).SiteApplies (request, name) → (authentication repaired).CheckSufficient (request, name)
) :=
CWE.AuthenticationNameExamples.repaired_sufficient

theorem authentication_name_repaired : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request, ¬ ImproperAlternateNameAuthentication (names repaired) request
) :=
CWE.AuthenticationNameExamples.repaired_excludes_name_failure

theorem authentication_name_actual_dependency : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request, (names rawNameOnly).nameBased request
) :=
CWE.AuthenticationNameExamples.raw_name_based

theorem authentication_name_missing_alias : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ImproperAlternateNameAuthentication (names rawNameOnly) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationNameExamples.alias_missing_authentication

theorem authentication_name_anonymous_alias : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ImproperAlternateNameAuthentication (names rawNameOnly) { AuthenticationExamples.noEvidence with claim := none }
) :=
CWE.AuthenticationNameExamples.anonymous_alias_missing_authentication

theorem authentication_name_feasible_entry : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in rawNameOnly AuthenticationExamples.noEvidence 2 = (none, true)
) :=
CWE.AuthenticationNameExamples.alias_entry_is_feasible

theorem authentication_name_primary_rejects : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in rawNameOnly AuthenticationExamples.noEvidence 0 = (some false, false)
) :=
CWE.AuthenticationNameExamples.primary_rejects_missing_evidence

theorem authentication_name_all_aliases : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request first second, canonical first = canonical second → repaired request first = repaired request second
) :=
CWE.AuthenticationNameExamples.arbitrary_aliases

theorem authentication_name_public : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request, repaired request 1 = (none, true)
) :=
CWE.AuthenticationNameExamples.public_name_may_skip_check

theorem authentication_name_valid_alias : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in repaired AuthenticationExamples.authentic 2 = (some true, true)
) :=
CWE.AuthenticationNameExamples.valid_alias_accepted

theorem authentication_name_invalid_alias : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in repaired AuthenticationExamples.noEvidence 2 = (some false, false)
) :=
CWE.AuthenticationNameExamples.alias_with_missing_evidence_rejected

theorem authentication_name_no_alias : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ run request, ¬ ImproperAlternateNameAuthentication { names run with resolves := fun _ name target => name = target } request
) :=
CWE.AuthenticationNameExamples.no_alias_relation_no_289

theorem authentication_name_unavailable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ run request, ¬ ImproperAlternateNameAuthentication { names run with available := fun _ _ => False } request
) :=
CWE.AuthenticationNameExamples.unavailable_alias_no_289

theorem authentication_name_independent_missing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request, ¬ ImproperAlternateNameAuthentication (names noChecks) request
) :=
CWE.AuthenticationNameExamples.non_name_based_missing_not_289

theorem authentication_name_rejection : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ∀ request, ¬ ImproperAlternateNameAuthentication (names rejectAll) request
) :=
CWE.AuthenticationNameExamples.rejecting_aliases_not_bypass

theorem authentication_name_nonrequired : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ¬ ImproperAlternateNameAuthentication (names rawNameOnly) { AuthenticationExamples.noEvidence with identityRequired := false, costly := false }
) :=
CWE.AuthenticationNameExamples.public_target_not_289

end VulnologyTests.Proofs.AuthenticationNameExamples
