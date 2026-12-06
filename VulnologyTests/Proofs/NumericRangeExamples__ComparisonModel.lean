import VulnologyExamples.NumericRangeExamples
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.NumericRangeExamples__ComparisonModel

theorem case_839_recorded_lower_comparison_can_be_wrong_with_both_factors_examined : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in
  let comparisons (r : Request) : List (Bool × (Int × Int)) :=
    [(true, (r.value, r.range.upper)), (false, (r.value, r.range.lower))]
  let verdict (r : Request) (factor : Bool) :=
    ((comparisons r).lookup factor).map (fun operands => decide (operands.1 ≤ operands.2))
  let wrong : Checker := fun r => ⟨verdict r true, verdict r false, verdict r false == some true⟩
  let compare : Comparison Request Int Bool :=
    ⟨fun _ => True, fun _ => True, Request.value, fun r => r.range.upper,
     fun r => verdict r true, fun _ => True, fun _ l r result => result = decide (l ≤ r)⟩
  let factors : FactorComparison Request Int Bool Bool :=
    ⟨compare, fun _ _ => True, fun _ _ => True, fun r factor => ∃ operands, (factor, operands) ∈ comparisons r⟩
  NumericRangeComparisonWithoutMinimumCheck (model wrong) below ∧ ¬ ComparisonWithMissingFactors factors below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in by
  constructor
  · refine ⟨⟨trivial, trivial, trivial⟩, ⟨⟨true, rfl, by change (true = true ↔ (0 : Int) ≤ 5); decide⟩, rfl⟩, ?_⟩
    intro sound
    have lower : (1 : Int) ≤ 0 := Decision.sound_accepted_implies_property sound rfl
    exact (by decide : ¬ (1 : Int) ≤ 0) lower
  · apply allRequiredFactors_exclude_missingComparisonFactors
    intro factor _
    cases factor
    · exact ⟨(0, 1), by decide⟩
    · exact ⟨(0, 5), by decide⟩

end VulnologyTests.Proofs.NumericRangeExamples__ComparisonModel
