namespace SourceFlowGraph

/-- Complete typed basic-block and arc inventory for the selected scope. -/
def graph : CWE.ControlFlowGraph.Graph Nat Nat :=
  ⟨[(0, ⟨0, []⟩), (1, ⟨0, [10]⟩), (2, ⟨0, [11]⟩), (3, ⟨0, [13, 11]⟩)],
    [⟨10, 0, 1⟩, ⟨11, 0, 2⟩, ⟨12, 1, 3⟩, ⟨13, 2, 3⟩]⟩

end SourceFlowGraph
