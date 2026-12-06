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
  ⟨resolve caller.lookup.1 caller.lookup.2,
   replay caller.available caller.requests caller.initial,
   caller.thrown.map (dispatch caller.outerCatches)⟩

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

/-! Exact original error, partial result, history and raw suffix evidence. -/
namespace SourceMissingHandlerEvidence
open CWE.ErrorHandlingPolicyRuntime CWE.MissingHandlerSourceBoundary SourceMissingHandlerInputs

theorem unknown_environment_has_no_default_execution :
  (SourceMissingHandlerBound.capture unknownEnvironmentCaller).result.replayed.1.state.failure = some .unknownEnvironment ∧
  (SourceMissingHandlerBound.capture unknownEnvironmentCaller).result.replayed.1.state.executions = [] := ⟨rfl, rfl⟩

theorem first_error_keeps_original_caller_all_frames_and_prior_history :
  (SourceMissingHandlerBound.capture caller).caller.requests = caller.requests ∧
  (SourceMissingHandlerBound.capture caller).result.replayed.1.state.failure = some .unsupported ∧
  (SourceMissingHandlerBound.capture caller).result.replayed.1.state.logs = [(0,[4])] ∧
  (SourceMissingHandlerBound.capture caller).result.replayed.1.history.length = 4 ∧
  (SourceMissingHandlerBound.capture caller).result.replayed.2.length = 3 ∧
  ((SourceMissingHandlerBound.capture caller).result.replayed.2[2]?).map (fun frame => (frame.before, frame.after)) =
    some ((SourceMissingHandlerBound.capture caller).result.replayed.1, (SourceMissingHandlerBound.capture caller).result.replayed.1) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem initially_failed_caller_has_no_new_effect_or_audit :
  (SourceMissingHandlerBound.capture failedCaller).result.replayed.1 = failedCaller.initial := rfl

theorem actual_no_throw_is_distinct_from_uncaught :
  (SourceMissingHandlerBound.capture noThrowCaller).result.dispatched = none ∧
  (SourceMissingHandlerBound.capture caller).result.dispatched = some (some (some .retry)) := ⟨rfl, rfl⟩

end SourceMissingHandlerEvidence
