import VulnologyTests.Assert
import VulnologyExamples.CookieCleartextExamples

namespace VulnologyTests.Rejections.CookieCleartextExamples

-- cookie-cleartext-session-storage-is-never-315-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in ¬ CleartextSensitiveCookie (currentModel sessionRun) ()
) :=
by exact CWE.CookieCleartextExamples.actual_clear_session_cookie_is_315_but_not_539.2

-- cookie-cleartext-public-encoding-is-encryption-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in DataProtectionProtocol.encrypted (.publicEncoding 777)
) :=
by decide

-- cookie-cleartext-unknown-representation-is-repaired-success-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true (program cookiePolicy [.issue {clearSession with representation := none}])).outcome = .done
) :=
by rfl

-- cookie-cleartext-first-failure-erases-stored-cookie-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie evaluate execute in open CWE.CookieCleartextRuntime in open CWE.CookieCleartextExamples in (evaluateRequest true partialRequest).state.entries = []
) :=
by rfl

end VulnologyTests.Rejections.CookieCleartextExamples
