namespace SourceStaticMember

open CWE.Material CWE.StaticMemberSource

def implementation := GroundedSource.snippet0
def visibility : CWE.Encapsulation.Source.Report := material% GroundedSource.snippet1
def construction : CWE.ClassConstruction.Source.Report := material% GroundedSource.snippet2
def approval : Option Approval := material% GroundedSource.snippet3

def input (revision visibleHash constructionHash : String) : Inputs :=
  ⟨⟨revision, implementation⟩, visibility, construction, visibleHash, constructionHash⟩

end SourceStaticMember
