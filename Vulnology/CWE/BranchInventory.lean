import Vulnology.CWE.CardinalityEvidence

/-! Facts about written control transfers within one approved code scope.
The host supplies the classification of each transfer and its enclosing
branching construct. Occurrences are source sites, not dynamic visits. -/
namespace CWE.BranchInventory

inductive TransferKind where
  | unconditionalBranch
  | conditionalBranch
  | structuredExit
  deriving DecidableEq

inductive Location where
  | insideBranchingStructure
  | outsideBranchingStructure
  deriving DecidableEq

structure Transfer where
  kind : TransferKind
  location : Location

structure Inventory (Site : Type) where
  transfers : List (Site × Transfer)

/-- An inventory may classify each site only once. -/
def Inventory.Complete {Site : Type} (inventory : Inventory Site) : Prop :=
  CardinalityEvidence.uniqueKeys inventory.transfers

instance {Site : Type} [DecidableEq Site] (inventory : Inventory Site) : Decidable inventory.Complete := by
  unfold Inventory.Complete
  infer_instance

def Inventory.unconditional {Site : Type} (inventory : Inventory Site) : List (Site × Transfer) :=
  inventory.transfers.filter (fun (_, transfer) => transfer.kind == .unconditionalBranch)

def Inventory.unconditionalSites {Site : Type} [DecidableEq Site] (inventory : Inventory Site) : List Site :=
  (inventory.unconditional.map Prod.fst).eraseDups

end CWE.BranchInventory
