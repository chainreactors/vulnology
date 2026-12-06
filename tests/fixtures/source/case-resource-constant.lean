namespace SourceCaseResourceConstant
open CWE.CaseResourceRuntime CWE.CaseResourceExamples

def program : Program := (.constant (.opened 4))
def evaluate (request : Request) : Evaluation :=
  CWE.CaseResourceRuntime.evaluate program request
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.CaseResourceRuntime.execute evaluate request history
end SourceCaseResourceConstant
