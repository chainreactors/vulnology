import Vulnology.CWE.CWE1080ExcessiveSourceLines
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.CWE1080ExcessiveSourceLines__CWE1120QuantitativeComplexity

theorem case_1080_to_1120_measure : (
open CWE in ∀ (a : SourceCodeLines.Inventory) (n : Nat), ExcessiveCodeComplexity (CodeComplexity.checkedCount (fun x : SourceCodeLines.Inventory => decide x.Complete) (fun x : SourceCodeLines.Inventory => x.codeLines.length)) (fun actual limit => limit < actual) a n ↔ a.Complete ∧ SourceCodeFileWithExcessiveLines a n
) :=
open CWE in fun a n => by
  rw [CodeComplexity.exceeds_count_iff]
  simp [SourceCodeFileWithExcessiveLines]

end VulnologyTests.Proofs.CWE1080ExcessiveSourceLines__CWE1120QuantitativeComplexity
