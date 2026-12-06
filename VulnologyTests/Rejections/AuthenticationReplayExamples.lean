import VulnologyTests.Assert
import VulnologyExamples.AuthenticationReplayExamples

namespace VulnologyTests.Rejections.AuthenticationReplayExamples

-- replay-omit-challenge-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay (context AuthenticationEntryProtocol.omitChallenge) original replay
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_stale_capture_replay

-- replay-nonce-reuse-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in ¬ CaptureReplay (context AuthenticationEntryProtocol.repaired) original reusedChallenge
) :=
CWE.AuthenticationReplayExamples.repaired_excludes_unsupported _ _ (by decide)

-- replay-owner-is-spoofing-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in AuthenticationSpoofing ownerContext.execution ownerReplay
) :=
CWE.AuthenticationReplayExamples.stale_replay_establishes_identity

-- replay-approved-reuse-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationReplayExamples in CaptureReplay authorizedContext originalBearer ownerBearer
) :=
CWE.AuthenticationReplayExamples.owner_bearer_without_reuse_permission

end VulnologyTests.Rejections.AuthenticationReplayExamples
