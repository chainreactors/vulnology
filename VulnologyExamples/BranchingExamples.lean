import Vulnology.Mod.BranchInventory

namespace CWE.BranchingExamples
open BranchInventory

def outside : Transfer := ⟨.unconditionalBranch, .outsideBranchingStructure⟩
def inside : Transfer := ⟨.unconditionalBranch, .insideBranchingStructure⟩
def ordinaryExit : Transfer := ⟨.structuredExit, .outsideBranchingStructure⟩
def conditional : Transfer := ⟨.conditionalBranch, .outsideBranchingStructure⟩

def contained : Inventory Nat := ⟨[(1, inside), (2, ordinaryExit), (3, conditional)]⟩
def mixed : Inventory Nat := ⟨[(1, inside), (2, outside), (3, ordinaryExit), (4, conditional)]⟩
def allInside : Inventory Nat := ⟨[(1, inside), (2, inside)]⟩
def soleOutside : Inventory Nat := ⟨[(1, outside)]⟩
def repeated : Inventory Nat := ⟨[(1, inside), (1, outside)]⟩
def empty : Inventory Nat := ⟨[]⟩

end CWE.BranchingExamples
