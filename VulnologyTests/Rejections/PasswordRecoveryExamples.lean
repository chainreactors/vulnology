import VulnologyTests.Assert
import VulnologyExamples.PasswordRecoveryExamples

namespace VulnologyTests.Rejections.PasswordRecoveryExamples

-- password-recovery-question-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.questionPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

-- password-recovery-wrongRecipient-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.wrongRecipientPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

-- password-recovery-unlimited-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.unlimitedPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

-- password-recovery-original-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.originalPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

-- password-recovery-ignored-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.WeakPasswordRecovery (CWE.PasswordRecoveryProtocol.model CWE.PasswordRecoveryProtocol.ignoredPolicy) request
) :=
CWE.PasswordRecoveryProtocol.repaired_excludes_all

end VulnologyTests.Rejections.PasswordRecoveryExamples
