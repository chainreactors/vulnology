namespace SourceStructuralEvidence

/-- Complete input for the selected structural metric, including its raw identities. -/
def inventory : CWE.AggregateMembers.Inventory Nat Nat := ⟨true, (3, 30) :: [(0, 10), (1, 10), (2, 20)], [(10, .nonPrimitive), (20, .primitive)]⟩

end SourceStructuralEvidence
