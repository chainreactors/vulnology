namespace SourceBranchInventory

open CWE.BranchInventory

/-- The complete source-site inventory for this selected code scope. -/
def inventory : Inventory Nat := ⟨[(1, ⟨.unconditionalBranch, .insideBranchingStructure⟩), (2, ⟨.unconditionalBranch, .outsideBranchingStructure⟩), (3, ⟨.structuredExit, .outsideBranchingStructure⟩)]⟩

end SourceBranchInventory
