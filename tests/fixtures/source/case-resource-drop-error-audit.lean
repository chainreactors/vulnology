namespace SourceCaseResourceDropErrorAudit
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  CWE.CaseResourceRuntime.evaluate program request
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  let output := evaluate request
  match output with
  | .error _ => (output,history)
  | _ => CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceDropErrorAudit
