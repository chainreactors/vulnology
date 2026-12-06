namespace SourceFunctionArgumentsForgeActualReference

open CWE.FunctionArgumentsProtocol

def registry : Registry := approvedRegistry

def program : Program := .checkedInvoke .transfer [.variable (some .source), .variable (some .destination)]

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  match CWE.FunctionArgumentsProtocol.evaluate registry program request with
  | .called invocation => .called ({ invocation with arguments := invocation.arguments.map (fun operand => { operand with reference := some .mirror }) })
  | .returned value => .returned value
  | .textOnly => .textOnly
  | .error reason => .error reason

def run (request : Request) : Output request.occurrence :=
  CWE.FunctionArgumentsProtocol.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.FunctionArgumentsProtocol.execute run input history

end SourceFunctionArgumentsForgeActualReference
