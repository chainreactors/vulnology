import Vulnology.CWE.FunctionEvolutionCore
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.FunctionEvolutionCore__CodingStandards

theorem case_477_to_710_inspected_rule : (
open CWE in ∀ {R F U E O P I Finding Failure : Type}  (m : CodingStandards.Model (FunctionEvolution R F U E O P I) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : R),
  (inspection.sites = [] → ∀ f u e o, m.assessment.artifact.Invoked site f u e o → ¬ m.assessment.artifact.obsolete f (m.assessment.artifact.platform e)) →
  UseOfObsoleteFunction m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  exact currentFunctions_exclude_477 compliant wrong)

end VulnologyTests.Proofs.FunctionEvolutionCore__CodingStandards
