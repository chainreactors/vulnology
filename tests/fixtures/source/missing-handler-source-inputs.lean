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
