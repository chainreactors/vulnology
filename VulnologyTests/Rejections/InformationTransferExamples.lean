import VulnologyTests.Assert
import VulnologyExamples.InformationTransferExamples

namespace VulnologyTests.Rejections.InformationTransferExamples

-- information-transfer-storage-is-transmission-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in SensitiveInformationInSentData (sentModel environment (workflow raw .document .json .archive)) ()
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in actual_delivered_sensitive_prefix_is_201_without_read.1

-- information-transfer-full-prepared-payload-as-sent-prefix-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in SensitiveInformationInSentData (sentModel environment (workflow raw .document .json .network .guest false (some 1))) ()
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in actual_delivered_sensitive_prefix_is_201_without_read.1

-- information-transfer-read-required-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in (workflow raw).readings = [(0,.obtained 91 1 [10,700,20,800])]
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in by rfl

-- information-transfer-stakeholder-sensitivity-is-denial-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in authorization environment 2 700 = some false
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in by rfl

-- information-transfer-released-resource-is-active-share-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in (evaluate raw (some environment) (prepareRequest .retired) (initial (some 8))).snapshots = [rawSnapshot]
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in by rfl

-- information-transfer-unknown-sensitivity-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in (evaluate safe (some { environment with sensitivity := none }) prepareRequest (initial (some 8))).failure = none
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in by rfl

-- information-transfer-bypassed-developer-denial-as-intended-overclaim
expect_proof_error
example : (
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in ExposureDueToIncompatiblePolicies (policyModel rejecting (rejectingOutput bypass)) ()
) :=
open CWE CWE.InformationTransferRuntime CWE.InformationTransferExamples in bypassing_developer_denial_is_not_developer_intended_213.2

end VulnologyTests.Rejections.InformationTransferExamples
