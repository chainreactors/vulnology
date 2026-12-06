import VulnologyTests.Assert
import VulnologyExamples.AuthenticationExamples

namespace VulnologyTests.Rejections.AuthenticationExamples

-- authentication-subject-only-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ ImproperAuthentication (authentication subjectOnly) invalidProof
) :=
CWE.AuthenticationExamples.repaired_excludes_287 _

-- authentication-no-context-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ WeakAuthentication (authentication omitChallenge) stale
) :=
CWE.AuthenticationExamples.repaired_excludes_1390 _

-- authentication-missing-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ¬ MissingCriticalAuthentication (critical unchecked) authentic
) :=
CWE.AuthenticationExamples.repaired_excludes_306 _

-- authentication-rejection-as-bypass-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ImproperAuthentication (authentication rejectAll) authentic
) :=
CWE.AuthenticationExamples.missing_check_is_287

-- authentication-anonymous-claim-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationExamples in ImproperAuthentication (authentication unchecked) { noEvidence with claim := none }
) :=
CWE.AuthenticationExamples.missing_check_is_287

end VulnologyTests.Rejections.AuthenticationExamples
