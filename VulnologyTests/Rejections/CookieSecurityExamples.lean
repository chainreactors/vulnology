import VulnologyTests.Assert
import VulnologyExamples.CookieSecurityExamples

namespace VulnologyTests.Rejections.CookieSecurityExamples

-- cookie-security-missing-secure-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveHttpsCookieWithoutSecure (model withoutSecure configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact repaired_excludes_614 configured

-- cookie-security-missing-httpOnly-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveCookieWithoutHttpOnly (model withoutHttpOnly configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact repaired_excludes_1004 configured

-- cookie-security-missing-sameSite-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in ¬ SensitiveCookieWithImproperSameSite (model withoutSameSite configured) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact repaired_excludes_1275 configured

-- cookie-security-none-always-unsafe-overclaim
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in SensitiveCookieWithImproperSameSite (model unsafeNone noneRequest) ()
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact insecure_none

-- cookie-security-unknown-cannot-model
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in True
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by let invalid := model (fun request => interpretObserved request none) configured; trivial

-- cookie-security-unknown-attributes-cannot-model
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in True
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by let invalid := model (fun request => interpretObserved request (some { observed with attributes := none })) configured; trivial

-- cookie-security-wrong-request-result
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in Nonempty (Result configured.id configured.cookie configured.context.id)
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact ⟨Result.set (show Output (configured.id + 1) configured.cookie configured.context.id from ⟨20, attributes⟩)⟩

-- cookie-security-wrong-cookie-result
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in Nonempty (Result configured.id configured.cookie configured.context.id)
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact ⟨Result.set (show Output configured.id (configured.cookie + 1) configured.context.id from ⟨20, attributes⟩)⟩

-- cookie-security-wrong-context-result
expect_proof_error
example : (
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in Nonempty (Result configured.id configured.cookie configured.context.id)
) :=
open CWE CWE.CookieSecurityProtocol CWE.CookieSecurityExamples in by exact ⟨Result.set (show Output configured.id configured.cookie (configured.context.id + 1) from ⟨20, attributes⟩)⟩

end VulnologyTests.Rejections.CookieSecurityExamples
