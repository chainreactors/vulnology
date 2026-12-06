import VulnologyTests.Assert
import VulnologyExamples.PrivateResourceExamples

namespace VulnologyTests.Rejections.PrivateResourceExamples

-- private-resource-crossed-projections-as-joint-availability
expect_proof_error
example : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources crossedAvailability ()
) :=
CWE.PrivateResourceExamples.private_available_is_402

-- private-resource-earlier-intent-as-later-product-intent
expect_proof_error
example : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources differentOccurrences true
) :=
CWE.PrivateResourceExamples.private_available_is_402

-- private-resource-another-descriptor-as-inherited-capability
expect_proof_error
example : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor wrongDescriptor ()
) :=
CWE.PrivateResourceExamples.inherited_sensitive_capability_is_403

-- private-resource-approved-authority-as-explicit-denial
expect_proof_error
example : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor authorized ()
) :=
CWE.PrivateResourceExamples.inherited_sensitive_capability_is_403

-- private-resource-unknown-authority-as-explicit-denial
expect_proof_error
example : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor unknownAuthority ()
) :=
CWE.PrivateResourceExamples.inherited_sensitive_capability_is_403

end VulnologyTests.Rejections.PrivateResourceExamples
