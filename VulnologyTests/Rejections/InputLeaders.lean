import VulnologyTests.Assert
import Vulnology.Mod.InputLeaders

namespace VulnologyTests.Rejections.InputLeaders

-- leader-missing-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model repair) [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

-- leader-malformed-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model repair) [1, 7, 8]
) :=
CWE.InputLeaderExamples.malformed_leader

-- leader-multiple-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model repair) [1, 2, 1, 2, 7]
) :=
CWE.InputLeaderExamples.multiple_leaders

-- leader-optional-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw false true) [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

-- leader-permitted-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization (model raw true false) [1, 2, 1, 2, 7]
) :=
CWE.InputLeaderExamples.multiple_leaders

-- leader-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization missingObservation [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

-- leader-other-wire-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization observationOnOtherWire [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

-- leader-other-outcome-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ImproperInputLeaderNeutralization observationOnOtherOutcome [7, 8]
) :=
CWE.InputLeaderExamples.missing_leader

-- leader-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.InputLeaderExamples in ¬ ImproperInputLeaderNeutralization (model raw) [7, 8]
) :=
CWE.InputLeaderExamples.repaired_all_rules_safe [7, 8] true true

end VulnologyTests.Rejections.InputLeaders
