namespace SourceFunctionArgumentsWrongOrder

open CWE.FunctionArgumentsProtocol

def registry : Registry := approvedRegistry

def program : Program := .invoke .orderOnly [.variable (some .destination), .variable (some .source)]

def reporting : Reporting := .erase

def evaluate (request : Request) : Evaluation request :=
  CWE.FunctionArgumentsProtocol.evaluate registry program request

def run (request : Request) : Output request.occurrence :=
  CWE.FunctionArgumentsProtocol.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.FunctionArgumentsProtocol.execute run input history

end SourceFunctionArgumentsWrongOrder
