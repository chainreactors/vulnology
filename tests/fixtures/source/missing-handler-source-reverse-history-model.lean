/-! Complete direct-Lean finite source. Returned operation failures and actual
throws are distinct inputs and semantics; neither is inferred from the other. -/
namespace SourceMissingHandler
open CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerInterpretation
open CWE.MissingHandlerSourceBoundary

def program : Program := ⟨CWE.MissingHandlerExamples.originalCode, CWE.MissingHandlerExamples.safeCatches⟩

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
  let actual := CWE.MissingHandlerSourceBoundary.run program caller
  { actual with replayed := ({ actual.replayed.1 with history := actual.replayed.1.history.reverse }, actual.replayed.2) }

end SourceMissingHandler

namespace SourceMissingHandlerBound
open CWE.MissingHandlerSourceBoundary

def capture (caller : Caller) : Capture :=
  ⟨SourceMissingHandler.program, caller, SourceMissingHandler.run caller⟩

end SourceMissingHandlerBound

namespace SourceMissingHandlerInputs
open CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerSourceBoundary
open CWE.MissingHandlerExamples

def safeProgram : Program := ⟨originalCode, safeCatches⟩
def missingBindingProgram : Program := ⟨missingBinding, safeCatches⟩
def missingDefinitionProgram : Program := ⟨missingDefinition, safeCatches⟩
def partialCatchProgram : Program := ⟨originalCode, partialCatches⟩
def swallowedProgram : Program := ⟨originalCode, noActionCatches⟩
def noLoggingProgram : Program := ⟨noLogging, safeCatches⟩
def duplicateBindingProgram : Program := ⟨ambiguousBinding, safeCatches⟩
def duplicateDefinitionProgram : Program := ⟨ambiguousDefinition, safeCatches⟩
def emptyBodyProgram : Program := ⟨emptyInline, safeCatches⟩
def lateErrorProgram : Program := ⟨lateError, safeCatches⟩

def priorState : Machine := { initial (some 30) with trace := [.attempt 98 none] }
def priorHistory : List Audit := [⟨98, summary priorState⟩, ⟨99, summary (initial (some 29))⟩]
def caller : Caller := {
  available := some host
  requests := [originalRequest, ⟨2, some .unsupported, some none, none⟩,
    ⟨3, some .inspectCode, some none, none⟩]
  initial := ⟨priorState, priorHistory⟩
  lookup := key
  occurrence := 11
  caller := 7
  thrown := some .missing
  outerCatches := [] }
def noThrowCaller : Caller := { caller with thrown := none }
def unknownEnvironmentCaller : Caller := { caller with available := none }
def unknownInputCaller : Caller := { caller with requests := [{ originalRequest with input := none }] }
def failedCaller : Caller := { caller with initial :=
  ⟨{ priorState with failure := some .unknownCase }, priorHistory⟩ }
def outerCaller : Caller := { caller with outerCatches := [(.missing, some .retry)] }

end SourceMissingHandlerInputs

/-! Actual complete original result differs under the same raw caller. -/
namespace SourceMissingHandlerEvidence

theorem complete_counterexample :
SourceMissingHandlerBound.capture SourceMissingHandlerInputs.caller = ⟨SourceMissingHandlerInputs.safeProgram, SourceMissingHandlerInputs.caller, (let caller := SourceMissingHandlerInputs.caller; let actual := CWE.MissingHandlerSourceBoundary.run SourceMissingHandlerInputs.safeProgram SourceMissingHandlerInputs.caller; { actual with replayed := ({ actual.replayed.1 with history := actual.replayed.1.history.reverse }, actual.replayed.2) })⟩ ∧
SourceMissingHandlerBound.capture SourceMissingHandlerInputs.caller ≠ CWE.MissingHandlerSourceBoundary.capture SourceMissingHandlerInputs.safeProgram SourceMissingHandlerInputs.caller ∧
(SourceMissingHandlerBound.capture SourceMissingHandlerInputs.caller).result ≠ CWE.MissingHandlerSourceBoundary.run SourceMissingHandlerInputs.safeProgram SourceMissingHandlerInputs.caller := by
  have difference : (SourceMissingHandlerBound.capture SourceMissingHandlerInputs.caller).result.replayed.1.history.head?.map (fun audit => audit.occurrence) ≠ (CWE.MissingHandlerSourceBoundary.capture SourceMissingHandlerInputs.safeProgram SourceMissingHandlerInputs.caller).result.replayed.1.history.head?.map (fun audit => audit.occurrence) := by decide
  refine ⟨rfl, ?_, ?_⟩
  · intro same
    exact difference (congrArg (fun value : CWE.MissingHandlerSourceBoundary.Capture => value.result.replayed.1.history.head?.map (fun audit => audit.occurrence)) same)
  · intro same
    exact difference (congrArg (fun value : CWE.MissingHandlerSourceBoundary.Result => value.replayed.1.history.head?.map (fun audit => audit.occurrence)) same)

end SourceMissingHandlerEvidence
