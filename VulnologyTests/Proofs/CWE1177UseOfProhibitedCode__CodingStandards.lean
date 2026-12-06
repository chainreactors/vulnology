import Vulnology.CWE.CWE1177UseOfProhibitedCode
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1177UseOfProhibitedCode__CodingStandards

theorem case_1177_to_710_inspected_rule : (
open CWE in ∀ {C S T Finding Failure : Type} [DecidableEq C] [DecidableEq T] (m : CodingStandards.Model (List (ProhibitedCode.Use C S T)) Finding Failure)
    (inspection : CodingStandards.Inspection m) (policy : ProhibitedCode.Policy C T),
  (inspection.sites = [] → ∀ u ∈ m.assessment.artifact, policy.decision u = .ok .permitted) →
  UseOfProhibitedCode policy m.assessment.artifact → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection policy sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨u,seen,forbidden⟩ := wrong
  simp [compliant u seen, Except.toOption] at forbidden)

end VulnologyTests.Proofs.CWE1177UseOfProhibitedCode__CodingStandards
