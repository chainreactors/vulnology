import Vulnology.CWE.CWE684SpecifiedFunctionality
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE684SpecifiedFunctionality__CodingStandards

theorem case_684_to_710_inspected_rule : (
open CWE in ∀ {C S I O P Finding Failure : Type}  (m : CodingStandards.Model (SpecifiedBehavior.PublishedModel C S I O P) Finding Failure)
    (inspection : CodingStandards.Inspection m) (context : C),
  (inspection.sites = [] → ∀ spec, m.assessment.artifact.published context spec → ∀ subject scenario actual, (m.assessment.artifact.behavior spec).specified context subject scenario → (m.assessment.artifact.behavior spec).performs context subject scenario actual → (m.assessment.artifact.behavior spec).conforms context subject scenario actual) →
  IncorrectProvisionOfSpecifiedFunctionality m.assessment.artifact context → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection context sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨spec,published,failure⟩ := wrong
  exact SpecifiedBehavior.conforming_performances_exclude_violation (compliant spec published) failure)

end VulnologyTests.Proofs.CWE684SpecifiedFunctionality__CodingStandards
