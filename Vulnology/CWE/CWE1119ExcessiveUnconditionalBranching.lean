import Vulnology.CWE.CardinalityEvidence
import Vulnology.CWE.CWE1075OutsideBranchingStructure

namespace CWE

/-- The number of static unconditional branch sites exceeds the independently
approved inclusive maximum for the same code scope. -/
def ExcessiveUseOfUnconditionalBranching {Site : Type} [DecidableEq Site]
    (inventory : BranchInventory.Inventory Site) (approvedMaximum : Nat) : Prop :=
  approvedMaximum < inventory.unconditionalSites.length

instance {Site : Type} [DecidableEq Site] (inventory : BranchInventory.Inventory Site) (approvedMaximum : Nat) :
    Decidable (ExcessiveUseOfUnconditionalBranching inventory approvedMaximum) := by
  unfold ExcessiveUseOfUnconditionalBranching
  infer_instance

end CWE
