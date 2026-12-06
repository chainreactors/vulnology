import Vulnology.CWE.EntityRelianceCore
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.EntityRelianceCore__CodingStandards

theorem case_758_to_710_inspected_rule : (
open CWE in ∀ {R E U Env O P Finding Failure : Type}  (m : CodingStandards.Model (EntityReliance R E U Env O P) Finding Failure)
    (inspection : CodingStandards.Inspection m) (request : R),
  (inspection.sites = [] → ∀ e u env o p, m.assessment.artifact.uses request e u env o → m.assessment.artifact.relies request e u env o p → m.assessment.artifact.guaranteed e u env p) →
  RelianceOnUnguaranteedBehavior m.assessment.artifact request → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection request sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  exact guaranteedActualReliance_excludes_758 compliant wrong)

end VulnologyTests.Proofs.EntityRelianceCore__CodingStandards
