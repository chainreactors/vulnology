import VulnologyTests.Assert
import VulnologyExamples.ResourcePhaseExamples

namespace VulnologyTests.Rejections.ResourcePhaseExamples

-- resource-phase-reject-read-as-configure
expect_proof_error
example : (
open CWE CWE.ResourcePhaseExamples in OperationInWrongPhase (service 7 (some .read)) 7 .serving
) :=
CWE.ResourcePhaseExamples.configure_while_serving

-- resource-phase-reject-unexecuted
expect_proof_error
example : (
open CWE CWE.ResourcePhaseExamples in OperationInWrongPhase (service 7 none) 7 .serving
) :=
CWE.ResourcePhaseExamples.configure_while_serving

-- resource-phase-reject-failed-close
expect_proof_error
example : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog false)) (outstanding 7 1 .reader) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.release_while_needed .reader

-- resource-phase-reject-other-lease
expect_proof_error
example : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 8 1 .reader) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.release_while_needed .reader

-- resource-phase-reject-ended-intent
expect_proof_error
example : (
open CWE CWE.ResourcePhaseExamples in PrematureResourceRelease (ResourceExamples.history (closeLog true)) (outstanding 7 0 .reader) 7 ⟨1, by decide⟩
) :=
CWE.ResourcePhaseExamples.release_while_needed .reader

end VulnologyTests.Rejections.ResourcePhaseExamples
