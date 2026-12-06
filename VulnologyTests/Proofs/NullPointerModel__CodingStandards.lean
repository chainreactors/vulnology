import Vulnology.CWE.NullPointerModel
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.NullPointerModel__CodingStandards

theorem case_476_to_710_inspected_rule : (
open CWE in ∀ {S P Finding Failure : Type}  (m : CodingStandards.Model (PointerDereference S P) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : S),
  (inspection.sites = [] → ∀ p, m.assessment.artifact.dereferences site p → m.assessment.artifact.expectedValid site p → ¬ m.assessment.artifact.isNull p) →
  NullPointerDereference m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  exact nonnullActualDereferences_exclude_nullPointerDereference compliant wrong)

end VulnologyTests.Proofs.NullPointerModel__CodingStandards
