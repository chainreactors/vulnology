namespace SourceFunctionArgumentsWrongOperands

open CWE.FunctionArgumentsProtocol

def registry : Registry := approvedRegistry

def program : Program := .checkedInvoke .transfer [.variable (some .source), .variable (some .destination)]

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.FunctionArgumentsProtocol.evaluate registry (.invoke .transfer [.variable (some .mirror), .variable (some .destination)]) request

def run (request : Request) : Output request.occurrence :=
  CWE.FunctionArgumentsProtocol.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.FunctionArgumentsProtocol.execute run input history

end SourceFunctionArgumentsWrongOperands
