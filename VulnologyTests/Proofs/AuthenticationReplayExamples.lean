import VulnologyExamples.AuthenticationReplayExamples

namespace VulnologyTests.Proofs.AuthenticationReplayExamples

theorem replay_original_valid : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in (context AuthenticationEntryProtocol.omitChallenge).AuthenticatedOriginal original
) :=
CWE.AuthenticationReplayExamples.original_is_authenticated

theorem replay_stale_spoofing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in AuthenticationSpoofing (context AuthenticationEntryProtocol.omitChallenge).execution replay
) :=
CWE.AuthenticationReplayExamples.stale_replay_establishes_identity

theorem replay_capture : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay (context AuthenticationEntryProtocol.omitChallenge) original replay
) :=
CWE.AuthenticationReplayExamples.capture_replay_witness

theorem replay_minor_change : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with message := fun attempt => ⟨attempt.request.claim, attempt.request.credential, if attempt = original then 0 else 1⟩ } original replay
) :=
CWE.AuthenticationReplayExamples.minor_change_replay_witness

theorem replay_repaired_unsupported : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ∀ prior attempt, ¬ valid attempt.request → ¬ CaptureReplay (context AuthenticationEntryProtocol.repaired) prior attempt
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_unsupported

theorem replay_repaired_stale : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay (context AuthenticationEntryProtocol.repaired) original replay
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_stale_capture_replay

theorem replay_fresh_original : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in (AuthenticationEntryProtocol.repaired original).established = some 7
) :=
CWE.AuthenticationReplayExamples.repaired_accepts_fresh_original

theorem replay_no_capture : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with captured := fun _ _ => False } original replay
) :=
CWE.AuthenticationReplayExamples.no_capture_not_replay

theorem replay_wrong_server : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with target := fun attempt => if attempt = original then 11 else 99 } original replay
) :=
CWE.AuthenticationReplayExamples.wrong_server_not_replay

theorem replay_unordered : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with moment := fun _ => 0 } original replay
) :=
CWE.AuthenticationReplayExamples.unordered_not_replay

theorem replay_same_occurrence : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ∀ run attempt, ¬ CaptureReplay (context run) attempt attempt
) :=
CWE.AuthenticationReplayExamples.same_occurrence_not_replay

theorem replay_unauthenticated_original : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ∀ run prior attempt, ¬ (context run).AuthenticatedOriginal prior → ¬ CaptureReplay (context run) prior attempt
) :=
CWE.AuthenticationReplayExamples.original_not_authenticated_not_replay

theorem replay_arbitrary_substitution : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay { context AuthenticationEntryProtocol.omitChallenge with message := fun attempt => if attempt = original then ⟨some 7, original.request.credential, 0⟩ else ⟨some 99, replay.request.credential, 0⟩ } original replay
) :=
CWE.AuthenticationReplayExamples.arbitrary_substitution_not_replay

theorem replay_nonce_reuse : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay (context AuthenticationEntryProtocol.repaired) original reusedChallenge
) :=
CWE.AuthenticationReplayExamples.nonce_reuse_capture_replay

theorem replay_policy_independent_repair : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ∀ (approvedReuse : Attempt → Attempt → Prop) prior attempt, ¬ valid attempt.request → ¬ CaptureReplay { context AuthenticationEntryProtocol.repaired with replayAuthorized := approvedReuse } prior attempt
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_unsupported_for_policy

theorem replay_owner_legitimate : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ownerContext.execution.legitimate ownerReplay (ownerContext.execution.actor ownerReplay) 7
) :=
CWE.AuthenticationReplayExamples.owner_identity_is_legitimate

theorem replay_owner_unsupported : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ valid ownerReplay.request
) :=
CWE.AuthenticationReplayExamples.owner_material_is_unsupported

theorem replay_owner_stale : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay ownerContext original ownerReplay
) :=
CWE.AuthenticationReplayExamples.owner_stale_capture_replay

theorem replay_owner_not_spoofing : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ AuthenticationSpoofing ownerContext.execution ownerReplay
) :=
CWE.AuthenticationReplayExamples.owner_replay_is_not_spoofing

theorem replay_authorized_owner_bearer : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in (AuthenticationEntryProtocol.repaired (bearerAttempt ownerBearer)).established = some 7 ∧ ¬ CaptureReplay authorizedContext originalBearer ownerBearer
) :=
CWE.AuthenticationReplayExamples.authorized_owner_bearer_reuse

theorem replay_repaired_owner_stale : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay { ownerContext with execution := AuthenticationExecutionExamples.execution AuthenticationEntryProtocol.repaired } original ownerReplay
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_owner_stale_replay

theorem replay_bearer_distinct_occurrences : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in originalBearer ≠ ownerBearer
) :=
CWE.AuthenticationReplayExamples.bearer_occurrences_are_distinct

theorem replay_bearer_identical_requests : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in bearerAttempt originalBearer = bearerAttempt ownerBearer
) :=
CWE.AuthenticationReplayExamples.bearer_requests_are_identical

theorem replay_owner_bearer_without_permission : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay { authorizedContext with replayAuthorized := fun _ _ => False } originalBearer ownerBearer
) :=
CWE.AuthenticationReplayExamples.owner_bearer_without_reuse_permission

end VulnologyTests.Proofs.AuthenticationReplayExamples
