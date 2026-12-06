import VulnologyExamples.AuthenticationExamples

namespace VulnologyTests.Proofs.AuthenticationExamples

theorem authentication_repaired_correct : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, Decision.Correct ((authentication repaired).Proven request) ((authentication repaired).check request)
) :=
CWE.AuthenticationExamples.repaired_correct

theorem authentication_repaired_sufficient : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, (authentication repaired).CheckSufficient request
) :=
CWE.AuthenticationExamples.repaired_sufficient

theorem authentication_repaired_287 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ ImproperAuthentication (authentication repaired) request
) :=
CWE.AuthenticationExamples.repaired_excludes_287

theorem authentication_repaired_1390 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ WeakAuthentication (authentication repaired) request
) :=
CWE.AuthenticationExamples.repaired_excludes_1390

theorem authentication_repaired_306 : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ MissingCriticalAuthentication (critical repaired) request
) :=
CWE.AuthenticationExamples.repaired_excludes_306

theorem authentication_authentic_accepted : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in repaired authentic = some true
) :=
CWE.AuthenticationExamples.authentic_accepted

theorem authentication_false_claim_rejected : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in repaired otherSubject = some false
) :=
CWE.AuthenticationExamples.false_claim_rejected

theorem authentication_no_evidence_rejected : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in repaired noEvidence = some false
) :=
CWE.AuthenticationExamples.missing_proof_rejected

theorem authentication_true_claim_not_proof : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in noEvidence.claim = some 7 ∧ ¬ (authentication blindlyAccept).Proven noEvidence ∧ WeakAuthentication (authentication blindlyAccept) noEvidence
) :=
CWE.AuthenticationExamples.true_claim_is_not_proof

theorem authentication_missing_check : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ImproperAuthentication (authentication unchecked) authentic
) :=
CWE.AuthenticationExamples.missing_check_is_287

theorem authentication_missing_critical : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in MissingCriticalAuthentication (critical unchecked) authentic
) :=
CWE.AuthenticationExamples.missing_check_is_306

theorem authentication_missing_not_weak : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ WeakAuthentication (authentication unchecked) request
) :=
CWE.AuthenticationExamples.missing_not_weak

theorem authentication_unverified_subject : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in WeakAuthentication (authentication subjectOnly) invalidProof
) :=
CWE.AuthenticationExamples.subject_without_verified_proof

theorem authentication_wrong_issuer : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in WeakAuthentication (authentication subjectOnly) otherIssuer
) :=
CWE.AuthenticationExamples.subject_from_wrong_issuer

theorem authentication_wrong_context : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in WeakAuthentication (authentication subjectOnly) stale
) :=
CWE.AuthenticationExamples.subject_from_wrong_context

theorem authentication_verified_stale : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in WeakAuthentication (authentication omitChallenge) stale
) :=
CWE.AuthenticationExamples.verified_but_stale

theorem authentication_rejection_sound : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, (authentication rejectAll).CheckSufficient request
) :=
CWE.AuthenticationExamples.rejecting_is_sufficient

theorem authentication_rejection_not_bypass : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ ImproperAuthentication (authentication rejectAll) request
) :=
CWE.AuthenticationExamples.rejected_claim_not_bypass

theorem authentication_false_rejection_incomplete : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ Decision.Correct ((authentication rejectAll).Proven authentic) ((authentication rejectAll).check authentic)
) :=
CWE.AuthenticationExamples.false_rejection_is_incomplete

theorem authentication_anonymous_missing_critical : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in MissingCriticalAuthentication (critical unchecked) { noEvidence with claim := none }
) :=
CWE.AuthenticationExamples.anonymous_missing_critical

theorem authentication_no_invented_claim : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ ImproperAuthentication (authentication unchecked) { noEvidence with claim := none }
) :=
CWE.AuthenticationExamples.anonymous_claim_not_fabricated

theorem authentication_costly_function : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in MissingCriticalAuthentication (critical unchecked) { noEvidence with identityRequired := false, costly := true }
) :=
CWE.AuthenticationExamples.resource_heavy_missing_authentication

theorem authentication_noncritical : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ MissingCriticalAuthentication (critical unchecked) { noEvidence with identityRequired := false, costly := false }
) :=
CWE.AuthenticationExamples.noncritical_no_306

theorem authentication_optional : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ ImproperAuthentication (authentication unchecked) { noEvidence with identityRequired := false, costly := false }
) :=
CWE.AuthenticationExamples.optional_identity_no_287

theorem authentication_performed_bad_not_missing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ MissingCriticalAuthentication (critical subjectOnly) invalidProof
) :=
CWE.AuthenticationExamples.performed_bad_check_not_missing

theorem authentication_critical_claim_binding : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, MissingCriticalAuthentication (critical unchecked) request → (∃ identity, request.claim = some identity) → ImproperAuthentication (authentication unchecked) request
) :=
CWE.AuthenticationExamples.missing_critical_with_claim

theorem authentication_unreached : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ ImproperAuthentication { authentication unchecked with reached := fun _ => False } request
) :=
CWE.AuthenticationExamples.unreached_not_287

theorem authentication_outside_scope : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ∀ request, ¬ MissingCriticalAuthentication { critical unchecked with authentication := { authentication unchecked with inScope := fun _ => False } } request
) :=
CWE.AuthenticationExamples.outside_scope_not_306

end VulnologyTests.Proofs.AuthenticationExamples
