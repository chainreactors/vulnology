import VulnologyTests.Assert
import VulnologyExamples.SessionCredentialExamples

namespace VulnologyTests.Rejections.SessionCredentialExamples

-- 1466-peer-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ ImproperSessionInvalidationAfterCredentialChange (view .initiatingOnly) false true 22
) :=
CWE.SessionCredentialExamples.protected_no_defect

-- 1466-flag-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ¬ ImproperSessionInvalidationAfterCredentialChange (view .inactiveFlagOnly) false true 22
) :=
CWE.SessionCredentialExamples.protected_no_defect

-- 1466-failed-change-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in ImproperSessionInvalidationAfterCredentialChange (requestView { request with change := CWE.PasswordChangeExamples.request }) false true 22
) :=
CWE.SessionCredentialExamples.no_revocation_is_defect

-- 1466-other-account-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionCredentialRuntime CWE.SessionCredentialExamples in usernameChange.Changed true 9
) :=
CWE.SessionCredentialExamples.actual_username_change

end VulnologyTests.Rejections.SessionCredentialExamples
