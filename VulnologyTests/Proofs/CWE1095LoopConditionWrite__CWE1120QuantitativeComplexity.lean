import Vulnology.CWE.CWE1095LoopConditionWrite
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.CWE1095LoopConditionWrite__CWE1120QuantitativeComplexity

theorem case_1095_to_1120_measure : (
open CWE in ∀ {S B : Type} [DecidableEq B] (x : List (LoopConditionWrite.Loop S B)), LoopConditionValueUpdated x ↔ ExcessiveCodeComplexity (CodeComplexity.checkedCount (fun _ : List (LoopConditionWrite.Loop S B) => true) (fun x : List (LoopConditionWrite.Loop S B) => (x.filter (fun loop => decide loop.updatesCondition)).length)) (fun actual limit => limit < actual) x 0
) :=
open CWE in fun x => by
  rw [LoopConditionWrite.updates_iff_excess, CodeComplexity.exceeds_count_iff]
  simp

end VulnologyTests.Proofs.CWE1095LoopConditionWrite__CWE1120QuantitativeComplexity
