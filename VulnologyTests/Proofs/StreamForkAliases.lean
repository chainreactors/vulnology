import Vulnology.CWE.StreamForkAliases

namespace VulnologyTests.Proofs.StreamForkAliases

theorem stream_fork_distinct_aliases : (
open CWE CWE.StreamFork in aliases.reference.resolves () true () ∧ aliases.reference.resolves () false () ∧ aliases.observed () true (some true) ∧ aliases.observed () false (some false) ∧ ¬ ImproperHandlingOfFileNamesThatIdentifyVirtualResources aliases ()
) :=
CWE.StreamFork.distinct_alias_handling

end VulnologyTests.Proofs.StreamForkAliases
