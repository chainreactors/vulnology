import Vulnology.Mod.ArchitectureLayers

namespace CWE.ArchitectureLayerExamples

open ArchitectureLayers

def exactThree : ApprovedRange := ⟨3, 3, by decide⟩
def threeOrFour : ApprovedRange := ⟨3, 4, by decide⟩
def exactlyFour : ApprovedRange := ⟨4, 4, by decide⟩

def baseline : Manifest Nat Nat where
  horizontal := [30, 40, 10]
  verticalUtilities := [10]
  placements := [(0, .horizontal 30), (1, .horizontal 40), (2, .horizontal 10),
    (3, .verticalUtility 10), (4, .horizontal 30), (5, .horizontal 10)]
  calls := [(0, 1), (0, 3), (2, 0), (2, 5), (4, 1)]

def crossLayer : Manifest Nat Nat := { baseline with calls := [(0, 2), (1, 2)] }
def distinctTargets : Manifest Nat Nat := { baseline with calls := [(0, 2), (1, 5)] }
def sharedUtility : Manifest Nat Nat := { baseline with calls := [(0, 3), (1, 3)] }
def unused : Manifest Nat Nat := { baseline with calls := [] }
def undeclaredControl : Manifest Nat Nat := { baseline with calls := [(0, 9)] }
def undeclaredLayer : Manifest Nat Nat := { baseline with placements := [(0, .horizontal 99)], calls := [] }
def ambiguousPlacement : Manifest Nat Nat := { baseline with placements := (0, .horizontal 10) :: baseline.placements }
def duplicateLayer : Manifest Nat Nat := { baseline with horizontal := [30, 40, 10, 10] }
def tooFew : Manifest Nat Nat := { baseline with horizontal := [], verticalUtilities := [], placements := [], calls := [] }
def tooMany : Manifest Nat Nat := { baseline with horizontal := [30, 40, 10, 50, 60] }

end CWE.ArchitectureLayerExamples
