namespace SourceCaseResourceInsensitive
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := foldedProgram
def evaluate (request : Request) : Evaluation :=
  CWE.CaseResourceRuntime.evaluate program request
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceInsensitive
