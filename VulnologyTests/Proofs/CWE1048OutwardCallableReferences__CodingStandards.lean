import Vulnology.CWE.CWE1048OutwardCallableReferences
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1048OutwardCallableReferences__CodingStandards

theorem case_1048_to_710_inspected_rule : (
open CWE in ∀ {O C Finding Failure : Type} [DecidableEq O] [DecidableEq C] (m : CodingStandards.Model (OutwardReferences.Inventory O C) Finding Failure)
    (inspection : CodingStandards.Inspection m) (maximum : Nat),
  (inspection.sites = [] → ∀ targets, m.assessment.artifact.targets = .ok targets → targets.length ≤ maximum) →
  CallableWithExcessiveOutwardReferences m.assessment.artifact maximum → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection maximum sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨targets,found,over⟩ := wrong
  cases observed : m.assessment.artifact.targets with
  | error reason => simp [observed, Except.toOption] at found
  | ok actual =>
    have same : actual = targets := by simpa [observed, Except.toOption] using found
    exact (Nat.not_lt_of_ge (same ▸ compliant actual observed)) over)

end VulnologyTests.Proofs.CWE1048OutwardCallableReferences__CodingStandards
