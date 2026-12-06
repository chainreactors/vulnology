import VulnologyTests.Assert
import VulnologyExamples.SessionArtifactExamples

namespace VulnologyTests.Rejections.SessionArtifactExamples

-- 1467-shared-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ¬ SingularAuthenticationArtifactForMultipleSessions (view (evaluate (.shared (some shared)) inventory))
) :=
CWE.SessionArtifactExamples.individual_no_1467

-- 1467-pair-is-global-overclaim
expect_proof_error
example : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in SingularAuthenticationArtifactForMultipleSessions (view (.completed mixedOutputs))
) :=
CWE.SessionArtifactExamples.shared_is_1467

-- 1467-one-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in SingularAuthenticationArtifactForMultipleSessions (view (.completed [issued first shared]))
) :=
CWE.SessionArtifactExamples.shared_is_1467

-- 1467-unknown-is-empty-overclaim
expect_proof_error
example : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (Selection.perSession (Artifact := Artifact)) none = .completed []
) :=
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in by decide

end VulnologyTests.Rejections.SessionArtifactExamples
