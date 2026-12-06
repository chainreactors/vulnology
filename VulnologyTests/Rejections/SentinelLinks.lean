import VulnologyTests.Assert
import Vulnology.CWE.SentinelLinks

namespace VulnologyTests.Rejections.SentinelLinks

-- sentinel-unchanged-terminal-overclaim
expect_proof_error
example : (
open CWE CWE.SentinelLinks in DeletionOfDataStructureSentinel (relink [none, none] ⟨0, by decide⟩ none) ()
) :=
CWE.SentinelLinks.extending_terminal_node

-- sentinel-unchanged-successor-overclaim
expect_proof_error
example : (
open CWE CWE.SentinelLinks in AdditionOfDataStructureSentinel (relink [some 1, none] ⟨0, by decide⟩ (some ⟨1, by decide⟩)) ()
) :=
CWE.SentinelLinks.cutting_successor

end VulnologyTests.Rejections.SentinelLinks
