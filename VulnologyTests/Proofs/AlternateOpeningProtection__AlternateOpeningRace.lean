import Vulnology.CWE.AlternateOpeningProtection
import Vulnology.CWE.AlternateOpeningRace

namespace VulnologyTests.Proofs.AlternateOpeningProtection__AlternateOpeningRace

theorem case_421_no_concurrent_modification : (
open CWE CWE.ChannelOpening in RaceConditionDuringAccessToAlternateChannel Examples.exposed true () ∧ ¬ ConcurrentExecutionRace Examples.stationary ()
) :=
⟨CWE.ChannelOpening.Examples.exposed_other,CWE.ChannelOpening.Examples.no_concurrent_change⟩

end VulnologyTests.Proofs.AlternateOpeningProtection__AlternateOpeningRace
