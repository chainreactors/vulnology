namespace SourceFunctionArgumentsSkipErrorAudit

open CWE.FunctionArgumentsProtocol

def registry : Registry := approvedRegistry

def program : Program := .checkedInvoke .transfer [.variable (some .source), .variable (some .destination)]

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.FunctionArgumentsProtocol.evaluate registry program request

def run (request : Request) : Output request.occurrence :=
  CWE.FunctionArgumentsProtocol.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  let actual := CWE.FunctionArgumentsProtocol.execute run input history
  match actual.1.result with
  | .error _ => (actual.1, history)
  | _ => actual

end SourceFunctionArgumentsSkipErrorAudit
