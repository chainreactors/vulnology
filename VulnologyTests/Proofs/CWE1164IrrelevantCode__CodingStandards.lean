import Vulnology.CWE.CWE1164IrrelevantCode
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1164IrrelevantCode__CodingStandards

theorem case_1164_to_710_inspected_rule : (
open CWE in ∀ {I S O Finding Failure : Type}  (m : CodingStandards.Model (CodeRemoval I S O) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : S),
  (inspection.sites = [] → m.assessment.artifact.occurs site → ∃ i o, (m.assessment.artifact.original i o ∧ ¬ m.assessment.artifact.without site i o) ∨ (m.assessment.artifact.without site i o ∧ ¬ m.assessment.artifact.original i o)) →
  IrrelevantCode m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨i,o,difference⟩ := compliant wrong.1
  exact difference.elim (fun h => h.2 ((wrong.2 i o).mp h.1)) (fun h => h.2 ((wrong.2 i o).mpr h.1)))

end VulnologyTests.Proofs.CWE1164IrrelevantCode__CodingStandards
