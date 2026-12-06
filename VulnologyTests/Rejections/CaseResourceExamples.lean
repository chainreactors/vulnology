import VulnologyTests.Assert
import VulnologyExamples.CaseResourceExamples

namespace VulnologyTests.Rejections.CaseResourceExamples

-- case-resource-always-fold-correct-overclaim
expect_proof_error
example : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ¬ImproperHandlingOfCaseSensitivity (model foldedProgram (request sensitive) overmatched overmatched_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in correct_insensitive_excluded

-- case-resource-exact-always-correct-overclaim
expect_proof_error
example : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ¬ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive) missed missed_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in correct_sensitive_excluded

-- case-resource-unknown-is-absent-overclaim
expect_proof_error
example : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram ⟨1,none,some insensitive,.openResource⟩ = .returned .absent
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in by decide

-- case-resource-wrong-resource-causal-overclaim
expect_proof_error
example : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model unrelatedProgram (request insensitive) unrelated unrelated_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in missed_case_insensitive_resource

end VulnologyTests.Rejections.CaseResourceExamples
