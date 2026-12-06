namespace SourceStructuralEvidence

/-- Complete input for the selected structural metric, including its raw identities. -/
def inventory : CWE.OutwardReferences.Inventory Nat Nat := ⟨0, [(0, .application 1), (1, .application 1), (2, .application 2), (3, .application 2), (4, .other)], 5 :: [0, 1, 2, 2, 3, 4]⟩

end SourceStructuralEvidence
