import VulnologyTests.Assert
import VulnologyExamples.SessionLogoutExamples

namespace VulnologyTests.Rejections.SessionLogoutExamples

-- 1465-client-only-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.checked_runtime_no_1465 CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout

-- 1465-inactive-flag-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout CWE.SessionProtocol.ignoreActive) false true 21
) :=
CWE.SessionLogoutExamples.checked_runtime_no_1465 CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.logout

-- 1465-timeout-as-logout-overclaim
expect_proof_error
example : (
CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.idle CWE.SessionProtocol.ignoreTimeout) false true 21
) :=
CWE.SessionLogoutExamples.client_only_logout_is_defect

-- 1465-wrong-session-as-logout-overclaim
expect_proof_error
example : (
CWE.ImproperSessionInvalidationAfterLogout (CWE.SessionLogoutExamples.model CWE.SessionExamples.login CWE.SessionExamples.started CWE.SessionExamples.original CWE.SessionExamples.started CWE.SessionExamples.original ⟨22, 1, .logout⟩ CWE.SessionProtocol.clientOnlyLogout) false true 21
) :=
CWE.SessionLogoutExamples.client_only_logout_is_defect

end VulnologyTests.Rejections.SessionLogoutExamples
