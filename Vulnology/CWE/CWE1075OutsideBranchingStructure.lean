import Vulnology.CWE.CardinalityEvidence
import Vulnology.CWE.BranchInventory

namespace CWE

/-- An unconditional transfer occurs at a source site outside any enclosing
branching structure in the approved source classification. -/
def UnconditionalControlTransferOutsideBranchingStructure {Site : Type}
    (inventory : BranchInventory.Inventory Site) : Prop :=
  inventory.unconditional.any (fun (_, transfer) => transfer.location == .outsideBranchingStructure) = true

instance {Site : Type} (inventory : BranchInventory.Inventory Site) :
    Decidable (UnconditionalControlTransferOutsideBranchingStructure inventory) := by
  unfold UnconditionalControlTransferOutsideBranchingStructure
  infer_instance

end CWE

namespace CWE.BranchInventory

theorem Inventory.outside_iff_excess (inventory : Inventory S) :
    UnconditionalControlTransferOutsideBranchingStructure inventory ↔
      0 < (inventory.unconditional.filter (fun row => row.2.location == .outsideBranchingStructure)).length := by
  simp [UnconditionalControlTransferOutsideBranchingStructure, List.length_pos_iff_exists_mem, List.any_eq_true,
    List.mem_filter]

end CWE.BranchInventory
