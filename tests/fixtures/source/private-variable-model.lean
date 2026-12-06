namespace SourcePrivateVariable

open CWE.Material CWE.PrivateVariableSource

def implementation := GroundedSource.snippet0
def visibility : CWE.Encapsulation.Source.Report := material% GroundedSource.snippet1
def relations : CWE.ClassRelations.Source.Report := material% GroundedSource.snippet2
def approval : Approval := material% GroundedSource.snippet3

def input (visibilityHash relationsHash : String) : Inputs :=
  ⟨implementation, visibility, relations, visibilityHash, relationsHash⟩

end SourcePrivateVariable
