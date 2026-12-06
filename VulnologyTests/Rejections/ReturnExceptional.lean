import VulnologyTests.Assert
import Vulnology.CWE.ReturnExceptional

namespace VulnologyTests.Rejections.ReturnExceptional

-- return-exceptional-missing-binding-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in ImproperExceptionalConditionCheck ((fromCheck unchecked).exceptionalChecks (fun _ _ => False)) (some 0, 0)
) :=
CWE.ReturnExceptionalExamples.taxonomy_does_not_supply_unusual_condition (some 0, 0)

end VulnologyTests.Rejections.ReturnExceptional
