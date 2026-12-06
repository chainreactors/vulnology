import VulnologyTests.Assert
import VulnologyExamples.FileInformationExamples

namespace VulnologyTests.Rejections.FileInformationExamples

-- file-information-unknown-actor-default-overclaim
expect_proof_error
example : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate false {fileRequest with actor := none}).outcome = .done
) :=
by rfl

-- file-information-outside-tree-is-under-root-overclaim
expect_proof_error
example : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (underRoot policy store ⟨[11,20],⟨5,some 4,20,.data []⟩⟩).toOption = some true
) :=
by rfl

-- file-information-protected-source-is-raw-accessible-overclaim
expect_proof_error
example : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (evaluate false protectedRequest).outcome = .done
) :=
by rfl

-- file-information-unknown-alias-is-direct-overclaim
expect_proof_error
example : (
open CWE CWE.FileInformationRuntime CWE.FileInformationExamples in (resolve {policy with routes := []} store [10,20]).toOption = some ⟨[10,20],⟨2,some 1,20,.data []⟩⟩
) :=
by rfl

end VulnologyTests.Rejections.FileInformationExamples
