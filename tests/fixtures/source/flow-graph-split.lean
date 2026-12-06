namespace SourceFlowGraph

/-- Complete typed basic-block and arc inventory for the selected scope. -/
def graph : CWE.ControlFlowGraph.Graph Nat Nat :=
  ⟨[(0, ⟨0, []⟩), (1, ⟨1, []⟩)],
    [⟨10, 0, 1⟩]⟩

end SourceFlowGraph
