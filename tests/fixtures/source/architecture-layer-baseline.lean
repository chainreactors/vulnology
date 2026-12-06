namespace SourceArchitecture

/-- The source owns all horizontal and utility layers, placements and calls. -/
def manifest : CWE.ArchitectureLayers.Manifest Nat Nat where
  horizontal := [30, 40, 10]
  verticalUtilities := [10]
  placements := [(0, .horizontal 30), (1, .horizontal 40), (2, .horizontal 10),
    (3, .verticalUtility 10), (4, .horizontal 30), (5, .horizontal 10)]
  calls := [(0, 1), (0, 3), (2, 0), (2, 5), (4, 1)]

end SourceArchitecture
