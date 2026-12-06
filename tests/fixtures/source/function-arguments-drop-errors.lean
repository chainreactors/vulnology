namespace SourceFunctionArgumentsDropErrors

open CWE.FunctionArgumentsProtocol

def registry : Registry := approvedRegistry

def program : Program := .checkedInvoke .transfer [.variable (some .source), .variable (some .destination)]

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.FunctionArgumentsProtocol.evaluate registry program request

def run (request : Request) : Output request.occurrence :=
  let output := CWE.FunctionArgumentsProtocol.present reporting (evaluate request)
  match output.result with
  | .error _ => { output with result := .value 0 }
  | _ => output

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.FunctionArgumentsProtocol.execute run input history

end SourceFunctionArgumentsDropErrors
