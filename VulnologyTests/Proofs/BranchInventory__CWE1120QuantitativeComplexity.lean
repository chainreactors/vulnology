import Vulnology.Mod.BranchInventory
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.BranchInventory__CWE1120QuantitativeComplexity

theorem case_1119_to_1120_measure : (
open CWE in ∀ {S : Type} [DecidableEq S] (a : BranchInventory.Inventory S) (n : Nat), ExcessiveCodeComplexity (CodeComplexity.checkedCount (fun x : BranchInventory.Inventory S => decide x.Complete) (fun x : BranchInventory.Inventory S => x.unconditionalSites.length)) (fun actual limit => limit < actual) a n ↔ a.Complete ∧ ExcessiveUseOfUnconditionalBranching a n
) :=
open CWE in fun a n => by
  rw [CodeComplexity.exceeds_count_iff]
  simp [ExcessiveUseOfUnconditionalBranching]

theorem case_1075_to_1120_measure : (
open CWE in ∀ {S : Type} [DecidableEq S] (x : BranchInventory.Inventory S), x.Complete → (UnconditionalControlTransferOutsideBranchingStructure x ↔ ExcessiveCodeComplexity (CodeComplexity.checkedCount (fun x : BranchInventory.Inventory S => decide x.Complete) (fun x : BranchInventory.Inventory S => (x.unconditional.filter (fun row => row.2.location == .outsideBranchingStructure)).length)) (fun actual limit => limit < actual) x 0)
) :=
open CWE in fun x complete => by
  rw [BranchInventory.Inventory.outside_iff_excess, CodeComplexity.exceeds_count_iff]
  simp [complete]

end VulnologyTests.Proofs.BranchInventory__CWE1120QuantitativeComplexity
