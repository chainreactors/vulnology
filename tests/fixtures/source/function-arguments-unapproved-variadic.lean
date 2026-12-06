namespace SourceFunctionArgumentsUnapprovedVariadic

open CWE.FunctionArgumentsProtocol

def registry : Registry := fun callee => if callee = .transfer then some ⟨[sourceSlot,destinationSlot], [], some numericSlot⟩ else approvedRegistry callee

def program : Program := .checkedInvoke .transfer [.variable (some .source), .variable (some .destination), .variable (some .source)]

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.FunctionArgumentsProtocol.evaluate registry program request

def run (request : Request) : Output request.occurrence :=
  CWE.FunctionArgumentsProtocol.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.FunctionArgumentsProtocol.execute run input history

end SourceFunctionArgumentsUnapprovedVariadic
