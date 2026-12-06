namespace SourceDrop

def check (state : CWE.PrivilegeDropExamples.State) : Option Bool :=
  some (!state.administrator)

end SourceDrop
