import VulnologyTests.Assert
import VulnologyExamples.BrowserStorageExamples

namespace VulnologyTests.Rejections.BrowserStorageExamples

-- browser-storage-unknown-headers-are-default-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy [.respond {page with headers := none}])).outcome = .done
) :=
by rfl

-- browser-storage-no-cache-is-no-store-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false cacheRequest).state.entries = []
) :=
by rfl

-- browser-storage-encrypted-cookie-has-no-disk-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false cookieRequest).state.entries = []
) :=
by rfl

-- browser-storage-failure-clears-real-cache-overclaim
expect_proof_error
example : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false partialRequest).state.entries = []
) :=
by rfl

end VulnologyTests.Rejections.BrowserStorageExamples
