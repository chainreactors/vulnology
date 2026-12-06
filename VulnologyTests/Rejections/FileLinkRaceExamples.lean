import VulnologyTests.Assert
import VulnologyExamples.FileLinkRaceExamples

namespace VulnologyTests.Rejections.FileLinkRaceExamples

-- 363-installed-as-absent
expect_proof_error
example : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples CWE.FileLinkChange.Examples in
¬ RaceConditionEnablingLinkFollowing (interpretation .unchecked) links initial
) :=
CWE.FileLinkChange.Examples.installed_link_reached

end VulnologyTests.Rejections.FileLinkRaceExamples
