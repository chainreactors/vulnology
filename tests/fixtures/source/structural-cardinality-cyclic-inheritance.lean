namespace SourceStructuralEvidence

/-- Complete input for the selected structural metric, including its raw identities. -/
def inventory : CWE.DirectInheritance.Hierarchy Nat := ⟨[0, 3, 1, 2, 4], (0, 4) :: [(1, 0), (1, 0), (1, 3), (2, 0), (4, 1)]⟩

end SourceStructuralEvidence
