import VulnologyExamples.AuthenticationExecutionExamples

namespace VulnologyTests.Proofs.AuthenticationExecutionExamples

theorem spoofing_repaired_sufficient : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt, (authentication AuthenticationEntryProtocol.repaired).CheckSufficient attempt
) :=
CWE.AuthenticationExecutionExamples.repaired_sufficient

theorem spoofing_repaired_enforces : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt identity, (execution AuthenticationEntryProtocol.repaired).establishes attempt identity → (authentication AuthenticationEntryProtocol.repaired).check attempt = some true
) :=
CWE.AuthenticationExecutionExamples.repaired_enforces

theorem spoofing_repaired_evidence_soundness : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt, (∀ identity, supports attempt.request attempt.request.credential identity → attempt.actor = identity) → ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) attempt
) :=
CWE.AuthenticationExecutionExamples.repaired_excludes_spoofing_with_evidence_soundness

theorem spoofing_repaired_rejects_unsupported : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt, ¬ valid attempt.request → (AuthenticationEntryProtocol.repaired attempt).established = none
) :=
CWE.AuthenticationExecutionExamples.repaired_rejects_unsupported

theorem spoofing_repaired_unsupported_safe : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt, ¬ valid attempt.request → ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) attempt
) :=
CWE.AuthenticationExecutionExamples.repaired_excludes_unsupported_spoofing

theorem spoofing_subject_only : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in AuthenticationSpoofing (execution AuthenticationEntryProtocol.subjectOnly) forged
) :=
CWE.AuthenticationExecutionExamples.subject_only_permits_spoofing

theorem spoofing_subject_only_weak : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in WeakAuthentication (authentication AuthenticationEntryProtocol.subjectOnly) forged
) :=
CWE.AuthenticationExecutionExamples.weak_check_is_actually_weak

theorem spoofing_ignored_rejection : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in AuthenticationSpoofing (execution ignoredDecision) missing
) :=
CWE.AuthenticationExecutionExamples.ignored_rejection_permits_spoofing

theorem spoofing_ignored_rejection_sound : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in (authentication ignoredDecision).CheckSufficient missing
) :=
CWE.AuthenticationExecutionExamples.ignored_rejection_check_is_sound

theorem spoofing_missing_check : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in AuthenticationSpoofing (execution missingDecision) missing
) :=
CWE.AuthenticationExecutionExamples.missing_check_permits_spoofing

theorem spoofing_repaired_forged : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in (AuthenticationEntryProtocol.repaired forged).established = none
) :=
CWE.AuthenticationExecutionExamples.repaired_rejects_forged

theorem spoofing_reject_all : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ attempt, ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.rejectAll) attempt
) :=
CWE.AuthenticationExecutionExamples.reject_all_excludes_spoofing

theorem spoofing_unattainable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ run attempt, ¬ AuthenticationSpoofing { execution run with canPresent := fun _ _ _ => False } attempt
) :=
CWE.AuthenticationExecutionExamples.unattainable_evidence_not_spoofing

theorem spoofing_unreachable : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ run attempt, ¬ AuthenticationSpoofing { execution run with feasible := fun _ => False } attempt
) :=
CWE.AuthenticationExecutionExamples.unreachable_not_spoofing

theorem spoofing_delegated : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ run attempt, ¬ AuthenticationSpoofing { execution run with legitimate := fun _ _ _ => True } attempt
) :=
CWE.AuthenticationExecutionExamples.delegated_identity_not_spoofing

theorem spoofing_no_claim : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ∀ run (attempt : Attempt), ¬ AuthenticationSpoofing (execution run) { attempt with request := { attempt.request with claim := none } }
) :=
CWE.AuthenticationExecutionExamples.no_claim_not_spoofing

theorem spoofing_stolen_current : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) stolenCurrent
) :=
CWE.AuthenticationExecutionExamples.stolen_current_proof_still_spoofs

theorem spoofing_stolen_current_sufficient : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in (authentication AuthenticationEntryProtocol.repaired).CheckSufficient stolenCurrent
) :=
CWE.AuthenticationExecutionExamples.stolen_current_check_still_sufficient

theorem spoofing_stolen_current_unsound_possession : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ¬ (∀ identity, supports stolenCurrent.request stolenCurrent.request.credential identity → stolenCurrent.actor = identity)
) :=
CWE.AuthenticationExecutionExamples.stolen_current_violates_possession_soundness

end VulnologyTests.Proofs.AuthenticationExecutionExamples
