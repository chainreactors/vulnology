import VulnologyExamples.FileLinkRaceExamples

namespace VulnologyTests.Proofs.FileLinkRaceExamples

theorem case_363_same_installation : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples CWE.FileLinkChange.Examples in
RaceConditionEnablingLinkFollowing (interpretation .unchecked) links initial
) :=
CWE.FileLinkChange.Examples.installed_link_reached

theorem case_363_numeric_race_without_link : (
open CWE CWE.CheckUseRuntime CWE.CheckUseExamples CWE.FileLinkChange.Examples in
∀ f : FileLinkChange Machine Event Designation Ticket ObjectId Empty, TimeOfCheckUseRace (interpretation .unchecked) initial ∧ ¬ RaceConditionEnablingLinkFollowing (interpretation .unchecked) f initial
) :=
CWE.FileLinkChange.Examples.numeric_without_links

end VulnologyTests.Proofs.FileLinkRaceExamples
