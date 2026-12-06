import VulnologyTests.Assert
import VulnologyExamples.ControlSphereFileExamples

namespace VulnologyTests.Rejections.ControlSphereFileExamples

-- control-sphere-file-open-as-read
expect_proof_error
example : (
(CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.openObservation).provided (CWE.ControlSphereFileExamples.boundary 0 0) 90 7 CWE.ControlSphereFileExamples.openObservation.raw.data.resource CWE.ControlSphereFileRuntime.Behavior.read
) :=
by
  unfold CWE.ControlSphereFileRuntime.model
  decide

-- control-sphere-file-wrong-object-as-safe
expect_proof_error
example : (
¬ CWE.ExposureOfResourceToWrongSphere (CWE.ControlSphereFileRuntime.model CWE.ControlSphereFileExamples.wrongRead) (CWE.ControlSphereFileExamples.boundary 3 0)
) :=
by
  exact CWE.ControlSphereFileRuntime.approved_original_intent_excludes_exposure
    (observation := CWE.ControlSphereFileExamples.wrongRead)
    (by decide) (CWE.ControlSphereFileExamples.boundary 3 0)

-- control-sphere-file-duplicate-intent-as-admitted
expect_proof_error
example : (
CWE.ControlSphereFileExamples.succeeded (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request (some {CWE.ControlSphereFileExamples.readContext with intent := [(CWE.ControlSphereFileExamples.intent 1 0 [10,20] 2 CWE.ControlSphereFileRuntime.Behavior.read, false), (CWE.ControlSphereFileExamples.intent 1 0 [10,20] 2 CWE.ControlSphereFileRuntime.Behavior.read, false)]})) (CWE.ControlSphereFileExamples.selection 1 0) = true
) :=
by decide

-- control-sphere-file-unknown-intent-as-admitted
expect_proof_error
example : (
CWE.ControlSphereFileExamples.succeeded (CWE.ControlSphereFileRuntime.capture CWE.ControlSphereFileExamples.readRun.request (some {CWE.ControlSphereFileExamples.readContext with intent := []})) (CWE.ControlSphereFileExamples.selection 1 0) = true
) :=
by decide

-- control-sphere-file-failed-command-as-successful
expect_proof_error
example : (
CWE.ControlSphereFileExamples.succeeded CWE.ControlSphereFileExamples.failedRun (CWE.ControlSphereFileExamples.selection 2 0) = true
) :=
by decide

end VulnologyTests.Rejections.ControlSphereFileExamples
