import VulnologyTests.Assert
import VulnologyExamples.InformationExposureExamples

namespace VulnologyTests.Rejections.InformationExposureExamples

-- information-exposure-disabled-debug-erases-code-overclaim
expect_proof_error
example : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in (effects (.debug false)).debugCode = []
) :=
by rfl

-- information-exposure-failed-log-inserts-overclaim
expect_proof_error
example : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in evaluate raw {sample (.log 3) with writerAvailable := some false} = .done (prepared (.log 3)) (effects (.log 3))
) :=
by rfl

-- information-exposure-unknown-authorization-means-denied-overclaim
expect_proof_error
example : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in evaluate raw {sample (.error .product) with authorization := none} = .done (prepared (.error .product)) (effects (.error .product))
) :=
by rfl

-- information-exposure-unpublished-error-is-readable-overclaim
expect_proof_error
example : (
open CWE CWE.InformationExposureRuntime CWE.InformationExposureExamples in evaluate raw {sample (.error .product) with publication := none} = .done (prepared (.error .product)) (effects (.error .product))
) :=
by rfl

end VulnologyTests.Rejections.InformationExposureExamples
