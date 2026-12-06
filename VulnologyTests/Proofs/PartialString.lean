import Vulnology.CWE.PartialString

namespace VulnologyTests.Proofs.PartialString

theorem case_187_to_1023_refinement : (
open CWE in ∀ {Occurrence : Type} {Entity : Type}
  {Operator : Type} {Factor : Type} {m : PartialStringComparison Occurrence Entity Operator Factor}
  {occurrence : Occurrence},
  (∃ first second, first ≠ second ∧ m.required occurrence first ∧ m.required occurrence second) →
    PartialStringComparisonWeakness m occurrence → ComparisonWithMissingFactors m.factors occurrence
) :=
@CWE.partialStringComparison_implies_missingFactors

end VulnologyTests.Proofs.PartialString
