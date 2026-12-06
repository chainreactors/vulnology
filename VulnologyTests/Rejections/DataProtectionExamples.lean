import VulnologyTests.Assert
import VulnologyExamples.DataProtectionExamples

namespace VulnologyTests.Rejections.DataProtectionExamples

-- data-protection-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ MissingEncryptionOfSensitiveData (handling raw transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact repaired_excludes_311 transmitted

-- data-protection-encoded-safe-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ CleartextTransmissionOfSensitiveData (disclosure encoded transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact repaired_excludes_319 transmitted

-- data-protection-weak-safe-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ InsufficientlyProtectedCredentials (credentials weak transmitted) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact repaired_excludes_522 transmitted

-- data-protection-tls-label-safe-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in ¬ UnprotectedLoginCredentials (loginModel trustTLSLabel transmitted login) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact repaired_excludes_523 transmitted login

-- data-protection-unknown-means-cleartext-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in interpretObserved transmitted none = .ok ⟨.clear transmitted.information⟩
) :=
by rfl

-- data-protection-wrong-information-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in (handling wrongInformation transmitted).Present () (.idealSealed 99 3) (.transmitted 7)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact ⟨trivial, trivial, rfl, rfl⟩

-- data-protection-unknown-cannot-be-execution-model
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in True
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by let invalid := handling (fun request => interpretObserved request none) transmitted; trivial

-- data-protection-wrong-occurrence-cannot-be-model
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in True
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by let invalid := handling wrongOccurrence transmitted; trivial

-- data-protection-wrong-channel-cannot-be-model
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in True
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by let invalid := handling wrongLocation transmitted; trivial

-- data-protection-wrong-occurrence-result-uninhabitable
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in Nonempty (Result transmitted.occurrence transmitted.location)
) :=
open CWE CWE.DataProtectionProtocol CWE.DataProtectionExamples in by exact ⟨Result.emitted (show Artifact (transmitted.occurrence + 1) transmitted.location from ⟨.clear 2⟩)⟩

end VulnologyTests.Rejections.DataProtectionExamples
