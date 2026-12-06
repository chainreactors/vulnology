import VulnologyTests.Assert
import VulnologyExamples.PasswordChangeExamples

namespace VulnologyTests.Rejections.PasswordChangeExamples

-- password-change-unchecked-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.UnverifiedPasswordChange (CWE.PasswordChangeProtocol.model CWE.PasswordChangeProtocol.unchecked) request
) :=
CWE.PasswordChangeProtocol.repaired_excludes_all

-- password-change-ignored-safety-overclaim
expect_proof_error
example : (
∀ request, ¬ CWE.UnverifiedPasswordChange (CWE.PasswordChangeProtocol.model CWE.PasswordChangeProtocol.ignored) request
) :=
CWE.PasswordChangeProtocol.repaired_excludes_all

-- password-change-no-original-always-rejects-overclaim
expect_proof_error
example : (
¬ (CWE.PasswordChangeProtocol.repaired { CWE.PasswordChangeExamples.request with evidence := CWE.PasswordChangeExamples.alternateEvidence }).Changed
) :=
by decide

end VulnologyTests.Rejections.PasswordChangeExamples
