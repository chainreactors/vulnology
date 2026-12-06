import VulnologyTests.Assert
import VulnologyExamples.SecurityRecordingExamples

namespace VulnologyTests.Rejections.SecurityRecordingExamples

-- security-recording-required-display-safety-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in ¬OmissionOfSecurityRelevantInformation (informationModel environment (evaluate { faithful with channel := .log } (some environment) ⟨223,some (.preview .alice .account .accountAlias)⟩ (initial (some 8)))) ()
) :=
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in (all_legal_inputs_preserve_security_and_complete (.preview .alice .account .accountAlias) (by decide)).1.1

-- security-recording-required-record-safety-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in ¬OmissionOfSecurityRelevantInformation (informationModel environment (output displayOnly)) ()
) :=
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in (all_legal_inputs_preserve_security_and_complete (.authenticate .alice .account .accountAlias .second) (by decide)).1.1

-- security-recording-alternate-canonical-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in canonicalComplete environment (output alternate) = true
) :=
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in by rfl

-- security-recording-public-excess-safety-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in ¬LoggingOfExcessiveData (handlingModel environment (output noisy)) ()
) :=
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in (all_legal_inputs_preserve_security_and_complete (.authenticate .alice .account .accountAlias .second) (by decide)).1.2.2.2

-- security-recording-compact-sensitive-excess-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in LoggingOfExcessiveData (handlingModel environment (output leaky)) ()
) :=
open CWE CWE.SecurityRecordingRuntime CWE.SecurityRecordingExamples in excessive_public_cells_hinder_real_processing.1

end VulnologyTests.Rejections.SecurityRecordingExamples
