import Vulnology.Mod.ArchitectureLayers
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.ArchitectureLayers__CodingStandards

theorem case_1044_to_710_inspected_rule : (
open CWE in ∀ {L C Finding Failure : Type}  (m : CodingStandards.Model (ArchitectureLayers.Manifest L C) Finding Failure)
    (inspection : CodingStandards.Inspection m) (bounds : ArchitectureLayers.ApprovedRange),
  (inspection.sites = [] → bounds.minimum ≤ m.assessment.artifact.horizontal.length ∧ m.assessment.artifact.horizontal.length ≤ bounds.maximum) →
  ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange m.assessment.artifact bounds → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection bounds sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  exact wrong.elim (Nat.not_lt_of_ge compliant.1) (Nat.not_lt_of_ge compliant.2))

theorem case_1092_to_710_inspected_rule : (
open CWE in ∀ {L C Finding Failure : Type} [DecidableEq L] [DecidableEq C] (m : CodingStandards.Model (ArchitectureLayers.Manifest L C) Finding Failure)
    (inspection : CodingStandards.Inspection m),
  (inspection.sites = [] → ∀ first ∈ m.assessment.artifact.calls, ∀ second ∈ m.assessment.artifact.calls, m.assessment.artifact.reusedControl first second = some false) →
  UseOfSameInvokableControlElementInMultipleArchitecturalLayers m.assessment.artifact → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨first,hf,hs⟩ := List.any_eq_true.mp wrong
  obtain ⟨second,hm,shared⟩ := List.any_eq_true.mp hs
  change (m.assessment.artifact.reusedControl first second == some true) = true at shared
  rw [compliant first hf second hm] at shared
  cases shared)

end VulnologyTests.Proofs.ArchitectureLayers__CodingStandards
