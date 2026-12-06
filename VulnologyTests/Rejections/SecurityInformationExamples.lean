import VulnologyTests.Assert
import VulnologyExamples.SecurityInformationExamples

namespace VulnologyTests.Rejections.SecurityInformationExamples

-- security-information-truncation-alone-parent-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in InformationLossOrOmission (lossModel environment (captureOnly .head)) ()
) :=
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in truncated_record_hampers_actual_later_analysis

-- security-information-duplicate-causality-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in InformationLossOrOmission (lossModel environment duplicateState) ()
) :=
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in truncated_record_hampers_actual_later_analysis

-- security-information-harmless-padding-truncation-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in TruncationOfSecurityRelevantInformation (truncationModel environment (workflow .withoutPadding)) ()
) :=
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in record_display_and_processing_truncation_are_222 .record

-- security-information-original-meaning-equality-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in attack.nature = benign.nature
) :=
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in by rfl

-- security-information-incorrect-record-safety-overclaim
expect_proof_error
example : (
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in certificate environment (workflow .corrupt) = true
) :=
open CWE CWE.SecurityInformationRuntime CWE.SecurityInformationExamples in by rfl

end VulnologyTests.Rejections.SecurityInformationExamples
