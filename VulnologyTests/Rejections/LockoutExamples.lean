import VulnologyTests.Assert
import VulnologyExamples.LockoutExamples

namespace VulnologyTests.Rejections.LockoutExamples

-- lockout-unsafe-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in ¬ OverlyRestrictiveAccountLockout (mechanism run strictPolicy approved)
) :=
CWE.LockoutExamples.approved_policy_no_645

-- lockout-fair-policy-attack-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in OverlyRestrictiveAccountLockout (mechanism run approved approved)
) :=
CWE.LockoutExamples.overly_restrictive_lockout

-- lockout-unlimited-attempts-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol CWE.LockoutExamples in (run approved (replay approved initial [attacker, attacker, attacker]) attacker).events.head? = some ⟨7, 10, .failed⟩
) :=
by rfl

end VulnologyTests.Rejections.LockoutExamples
