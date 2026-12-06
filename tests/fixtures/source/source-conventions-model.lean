namespace SourceConventions

open CWE.Material CWE.Conventions.Text

def file : File := ⟨"widget", GroundedSource.snippet0⟩
def policy : Source.Policy := material% GroundedSource.snippet1

def assessment := policy.assess file

end SourceConventions
