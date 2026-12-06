namespace SourceCaseResourceUnknownTargetFallback
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  CWE.CaseResourceRuntime.evaluate program { request with target := some (request.target.getD ⟨0,[],.asciiInsensitive⟩) }
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceUnknownTargetFallback
