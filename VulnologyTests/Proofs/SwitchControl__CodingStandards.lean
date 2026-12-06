import Vulnology.CWE.SwitchControl
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.SwitchControl__CodingStandards

theorem case_484_to_710_inspected_rule : (
open CWE in ∀ {S I B Finding Failure : Type}  (m : CodingStandards.Model (SwitchExecution S I B) Finding Failure)
    (inspection : CodingStandards.Inspection m) (site : S),
  (inspection.sites = [] → ∀ i (prior : List B) first next rest, m.assessment.artifact.approvedInput site i → m.assessment.artifact.executed site i (prior ++ first :: next :: rest) → first ≠ next → m.assessment.artifact.intendedStop site first → ¬ m.assessment.artifact.omittedBreak first) →
  OmittedBreakInSwitch m.assessment.artifact site → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection site sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨_,i,prior,first,next,rest,approved,ran,distinct,_,_,missing,stop⟩ := wrong
  exact compliant i prior first next rest approved ran distinct stop missing)

end VulnologyTests.Proofs.SwitchControl__CodingStandards
