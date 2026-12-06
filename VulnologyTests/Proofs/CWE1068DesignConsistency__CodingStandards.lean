import Vulnology.CWE.CWE1068DesignConsistency
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1068DesignConsistency__CodingStandards

theorem case_1068_to_710_inspected_rule : (
open CWE in ∀ {P A V S Finding Failure : Type} [DecidableEq P] [DecidableEq V] (m : CodingStandards.Model (DesignConsistency.Design P A V S × ClaimObservation.Behavior P A V) Finding Failure)
    (inspection : CodingStandards.Inspection m),
  (inspection.sites = [] → ∀ c ∈ m.assessment.artifact.1.claims, c.portion = m.assessment.artifact.2.portion → ∀ v, m.assessment.artifact.2.observe c.aspect = some v → c.value = v) →
  InconsistencyBetweenImplementationAndDocumentedDesign m.assessment.artifact.1 m.assessment.artifact.2 → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨c,member,diff⟩ := wrong
  obtain ⟨portion,v,seen,unequal⟩ := (ClaimObservation.Claim.contradicted_iff c m.assessment.artifact.2).mp diff
  exact unequal (compliant c member portion v seen))

end VulnologyTests.Proofs.CWE1068DesignConsistency__CodingStandards
