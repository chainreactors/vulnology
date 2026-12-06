namespace SourceCaseResourceForgeResult
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  match CWE.CaseResourceRuntime.evaluate program request with
  | .ran event => .ran { event with result := !event.result }
  | other => other
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceForgeResult
