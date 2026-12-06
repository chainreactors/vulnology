import Vulnology.CWE.SentinelLinks

namespace VulnologyTests.Proofs.SentinelLinks

theorem case_463_linked_list_end : (
open CWE CWE.SentinelLinks in DeletionOfDataStructureSentinel (relink [none, none] ⟨0, by decide⟩ (some ⟨1, by decide⟩)) ()
) :=
CWE.SentinelLinks.extending_terminal_node

theorem case_464_linked_list_end : (
open CWE CWE.SentinelLinks in AdditionOfDataStructureSentinel (relink [some 1, none] ⟨0, by decide⟩ none) ()
) :=
CWE.SentinelLinks.cutting_successor

end VulnologyTests.Proofs.SentinelLinks
