/-! Complete direct-Lean finite source. Returned operation failures and actual
throws are distinct inputs and semantics; neither is inferred from the other. -/
namespace SourceMissingHandler
open CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation
open CWE.MissingHandlerSourceBoundary

def program : Program := ⟨CWE.MissingHandlerExamples.ambiguousDefinition, CWE.MissingHandlerExamples.safeCatches⟩

def resolve (site : Site) (protocol : Protocol) : Except Failure Body :=
  CWE.ErrorHandlingPolicyRuntime.resolve program.code site protocol

def evaluate (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  CWE.ErrorHandlingPolicyRuntime.evaluate program.code available request state

def execute (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  CWE.ErrorHandlingPolicyRuntime.execute (CWE.ErrorHandlingPolicyRuntime.evaluate program.code) available request state history

def replay (available : Option Environment) (requests : List Request) (initialSnapshot : Snapshot) : Snapshot × List Frame :=
  CWE.ErrorHandlingPolicyRuntime.replay (requests.map fun request => ⟨program.code, available, request⟩) initialSnapshot

def dispatch (outer : CatchTable) (event : CWE.ExceptionExamples.Error) : Option (Option CWE.ExceptionExamples.Response) :=
  CWE.ExceptionExamples.dispatch (program.catches ++ outer) event

def exceptionCall (caller : Caller) : ExceptionCall :=
  ⟨caller.occurrence, caller.caller, caller.thrown, program.catches ++ caller.outerCatches⟩

def run (caller : Caller) : Result :=
  ⟨resolve caller.lookup.1 caller.lookup.2,
   replay caller.available caller.requests caller.initial,
   caller.thrown.map (dispatch caller.outerCatches)⟩

end SourceMissingHandler
