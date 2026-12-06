import VulnologyTests.Assert
import Vulnology.CWE.HiddenFunctionality

namespace VulnologyTests.Rejections.HiddenFunctionality

-- 912-documented-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in HiddenFunctionality documentedOnly.model ()
) :=
by decide

-- 506-unassessed-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in hiddenUpload.embeddedMalicious
) :=
by decide

-- 507-documented-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in TrojanHorse documentedOnly.model ()
) :=
by decide

-- 508-replicating-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in NonReplicatingMaliciousCode replicating.model ()
) :=
by decide

-- 509-resident-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in ReplicatingMaliciousCode hiddenUpload.model ()
) :=
by decide

-- 510-documented-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in Trapdoor documentedOnly.model ()
) :=
by decide

-- 512-documented-overclaim
expect_proof_error
example : (
open CWE CWE.HiddenFunctionality in Spyware documentedOnly.model ()
) :=
by decide

end VulnologyTests.Rejections.HiddenFunctionality
