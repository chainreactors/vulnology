import Vulnology.CWE.CWE1041RedundantCode
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1041RedundantCode__CodingStandards

theorem case_1041_to_710_inspected_rule : (
open CWE in ∀ {C T Finding Failure : Type}  (m : CodingStandards.Model (RedundantCode.Fragment C T × RedundantCode.Fragment C T) Finding Failure)
    (inspection : CodingStandards.Inspection m),
  (inspection.sites = [] → m.assessment.artifact.1.code ≠ [] → m.assessment.artifact.1.code = m.assessment.artifact.2.code → m.assessment.artifact.1.callable = m.assessment.artifact.2.callable) →
  UseOfRedundantCode m.assessment.artifact.1 m.assessment.artifact.2 → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  exact wrong.1 (compliant wrong.2.1 wrong.2.2))

end VulnologyTests.Proofs.CWE1041RedundantCode__CodingStandards
