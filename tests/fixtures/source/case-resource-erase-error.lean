namespace SourceCaseResourceEraseError
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  match CWE.CaseResourceRuntime.evaluate program request with
  | .error _ => .returned .absent
  | other => other
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceEraseError
