import VulnologyTests.Assert
import VulnologyExamples.ProcessInformationExamples

namespace VulnologyTests.Rejections.ProcessInformationExamples

-- process-information-overclaim-526-implies-214
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel envOnly envOnlyContext (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by simp only [env_only_no_214 0]

-- process-information-overclaim-214-implies-526
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel argumentRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by simp only [argument_invocation_has_no_environment_storage_526 0]

-- process-information-overclaim-weak-safe-214
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ¬ VisibleSensitiveProcessInvocation (invocationModel weakRequest context (by rfl)) 2
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by
  change ¬ VisibleSensitiveProcessInvocation (invocationModel weakRequest context (by rfl)) 2
  simp only [weak_cipher_is_214,not_true_eq_false]

-- process-information-overclaim-encoding-safe-526
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ¬ CleartextSensitiveEnvironmentVariable (environmentModel encodedRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by
  change ¬ CleartextSensitiveEnvironmentVariable (environmentModel encodedRequest context (by rfl)) 0
  simp only [public_encoding_is_actual_unencrypted_environment_526,not_true_eq_false]

-- process-information-overclaim-ideal-without-key-plain
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in recoverCarrier (some []) 3 (.idealSealed 50 7) = .ok (some 7)
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-unknown-keys-known-empty
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in recoverCarrier none 3 (.idealSealed 50 7) = .ok none
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-raw-needs-keys
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate rawUnknownKeys).error = some .unknownKeys
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-inspect-is-recovery
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in readValues (evaluate {idealRequest with commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],.inspect 3 2 .environment]}) = [7]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-remove-erases-storage
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate unsetRequest).state.storage = []
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-failed-recovery-erases-reading
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate partialReading).state.readings = []
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-empty-invocation-needs-visibility
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate emptyInvocation).error = some .unknownVisibility
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

-- process-information-overclaim-cross-os-inheritance-allowed
expect_proof_error
example : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate (referenceRequest [.setEnvironment 4 100 (expression .clear),.invoke 2 4 (some .all) [] []])).error = none
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in by rfl

end VulnologyTests.Rejections.ProcessInformationExamples
