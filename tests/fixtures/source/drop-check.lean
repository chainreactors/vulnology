namespace SourceDrop

def check (state : CWE.PrivilegeDropExamples.State) : Option Bool :=
  some (decide (state.administrator = false ∧ state.network = false))

end SourceDrop
