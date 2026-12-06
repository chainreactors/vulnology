namespace SourceBranchInventory

open CWE.BranchInventory

/-- The complete source-site inventory for this selected code scope. -/
def inventory : Inventory Nat := ⟨[(1, ⟨.unconditionalBranch, .insideBranchingStructure⟩), (2, ⟨.unconditionalBranch, .insideBranchingStructure⟩), (3, ⟨.structuredExit, .outsideBranchingStructure⟩), (4, ⟨.conditionalBranch, .outsideBranchingStructure⟩)]⟩

end SourceBranchInventory
