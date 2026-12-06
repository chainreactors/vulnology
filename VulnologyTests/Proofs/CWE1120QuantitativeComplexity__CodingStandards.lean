import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1120QuantitativeComplexity__CodingStandards

theorem case_1120_to_710_inspected_rule : (
open CWE in ∀ {S E N L Finding Failure : Type}  (m : CodingStandards.Model (S) Finding Failure)
    (inspection : CodingStandards.Inspection m) (measure : S → Except E N) (above : N → L → Prop) (limit : L),
  (inspection.sites = [] → ∃ n, measure m.assessment.artifact = .ok n ∧ ¬ above n limit) →
  ExcessiveCodeComplexity measure above m.assessment.artifact limit → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection measure above limit sound wrong => inspection.establishes (fun empty => by
  have compliant := sound empty
  obtain ⟨n,measured,within⟩ := compliant
  obtain ⟨actual,seen,over⟩ := wrong
  have same : n = actual := by simpa [measured, Except.toOption] using seen
  exact within (same ▸ over))

end VulnologyTests.Proofs.CWE1120QuantitativeComplexity__CodingStandards
