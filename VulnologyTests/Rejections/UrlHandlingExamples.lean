import VulnologyTests.Assert
import VulnologyExamples.UrlHandlingExamples

namespace VulnologyTests.Rejections.UrlHandlingExamples

-- url-handling-wrong-omit-safe-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ∀ request, ¬ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) request
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by intro request bad; exact plain_omission_no_177 bad

-- url-handling-unknown-weakness-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) ⟨1,none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by refine ⟨trivial,⟨rfl,by decide⟩,?_,?_,?_,?_⟩

-- url-handling-invalid-byte-empty-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in (evaluate (.single .uriComponent) ⟨1,some [256]⟩).outcome = .value []
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by decide

-- url-handling-form-is-uri-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in evaluate (.single .formComponent) form = evaluate (.single .uriComponent) form
) :=
open CWE CWE.UrlByteCodec CWE.UrlHandlingRuntime CWE.UrlHandlingExamples in by decide

end VulnologyTests.Rejections.UrlHandlingExamples
