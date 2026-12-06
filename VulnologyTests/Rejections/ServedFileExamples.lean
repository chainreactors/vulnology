import VulnologyTests.Assert
import VulnologyExamples.ServedFileExamples

namespace VulnologyTests.Rejections.ServedFileExamples

-- served-file-unknown-actor-default-overclaim
expect_proof_error
example : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false {webRequest with actor := none}).outcome = .done
) :=
by rfl

-- served-file-unknown-catalog-is-raw-overclaim
expect_proof_error
example : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (select {policy with catalog := none} 20).toOption = some ⟨.suffix "inc",.unhandled,.raw⟩
) :=
by rfl

-- served-file-delivery-failure-erases-placement-overclaim
expect_proof_error
example : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (evaluate false deniedRequest).state.files.store = store
) :=
by rfl

-- served-file-unknown-root-is-disabled-overclaim
expect_proof_error
example : (
open CWE CWE.ServedFileRuntime CWE.ServedFileExamples in (inside {policy with roots := fun _ => none} .ftp store ⟨[11,21],⟨4,some 2,21,.data []⟩⟩).toOption = some false
) :=
by rfl

end VulnologyTests.Rejections.ServedFileExamples
