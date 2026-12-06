import VulnologyTests.Assert
import VulnologyExamples.CacheExpirationExamples

namespace VulnologyTests.Rejections.CacheExpirationExamples

-- 1473-support-without-read-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperExpirationOfCachedData (CWE.CacheExpirationInterpretation.model CWE.CacheExpirationExamples.known CWE.CacheExpirationExamples.silent) ()
) :=
CWE.CacheExpirationExamples.supported_without_read_is_1473

-- 1473-report-repairs-expiration-overclaim
expect_proof_error
example : (
(CWE.CacheExpirationRuntime.evaluate .reportOnly CWE.CacheExpirationExamples.environment CWE.CacheExpirationExamples.cache CWE.CacheExpirationExamples.request).1 = (CWE.CacheExpirationRuntime.evaluate .repair CWE.CacheExpirationExamples.environment CWE.CacheExpirationExamples.cache CWE.CacheExpirationExamples.request).1
) :=
by decide

-- 1473-unknown-configuration-is-absence-overclaim
expect_proof_error
example : (
CWE.CacheExpirationInput.admit CWE.CacheExpirationExamples.environment [(CWE.CacheExpirationExamples.key, { CWE.CacheExpirationExamples.entry with configuration := none })] CWE.CacheExpirationExamples.request = .ok CWE.CacheExpirationExamples.known
) :=
by rfl

-- 1473-reset-origin-preserves-expiration-overclaim
expect_proof_error
example : (
(CWE.CacheExpirationRuntime.evaluate .resetOrigin CWE.CacheExpirationExamples.environment (CWE.CacheExpirationExamples.configuredCache (.specified (.period 20))) CWE.CacheExpirationExamples.readRequest).1.entries = (CWE.CacheExpirationExamples.configuredCache (.specified (.period 20))).entries
) :=
by decide

-- 1473-calendar-token-is-epoch-overclaim
expect_proof_error
example : (
CWE.CacheExpirationInput.resolve CWE.CacheExpirationExamples.environment CWE.CacheExpirationExamples.key CWE.CacheExpirationExamples.entry (.specified (.date 7)) = .ok (some 7)
) :=
by rfl

end VulnologyTests.Rejections.CacheExpirationExamples
