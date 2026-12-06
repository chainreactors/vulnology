namespace SourceBranchInventory

open CWE.BranchInventory

/-- The complete source-site inventory for this selected code scope. -/
def inventory : Inventory Nat := ⟨[(1, ⟨.unconditionalBranch, .insideBranchingStructure⟩), (1, ⟨.unconditionalBranch, .outsideBranchingStructure⟩)]⟩

end SourceBranchInventory
