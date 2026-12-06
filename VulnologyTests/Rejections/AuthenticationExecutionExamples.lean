import VulnologyTests.Assert
import VulnologyExamples.AuthenticationExecutionExamples

namespace VulnologyTests.Rejections.AuthenticationExecutionExamples

-- spoofing-subject-only-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.subjectOnly) forged
) :=
open CWE.AuthenticationExecutionExamples in repaired_excludes_unsupported_spoofing forged (by decide)

-- spoofing-ignored-rejection-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ¬ AuthenticationSpoofing (execution ignoredDecision) missing
) :=
open CWE.AuthenticationExecutionExamples in repaired_excludes_unsupported_spoofing missing (by decide)

-- spoofing-possession-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationExecutionExamples in ¬ AuthenticationSpoofing (execution AuthenticationEntryProtocol.repaired) stolenCurrent
) :=
open CWE.AuthenticationExecutionExamples in repaired_excludes_spoofing_with_evidence_soundness stolenCurrent (by intro identity evidence; rfl)

end VulnologyTests.Rejections.AuthenticationExecutionExamples
