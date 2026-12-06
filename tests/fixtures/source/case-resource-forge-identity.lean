namespace SourceCaseResourceForgeIdentity
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  CWE.CaseResourceRuntime.evaluate program { request with target := request.target.map (fun target => { target with identity := 77 }) }
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceForgeIdentity
