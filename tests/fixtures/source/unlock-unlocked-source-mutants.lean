/-! Negative controls intentionally change behavior or erase evidence. Their
strict goals retain the entire approved ordered contract, including safety,
productive behavior, every observation and all input/output preservation. -/
namespace SourceUnlockUnlockedMutants

open CWE CWE.LockProgressRuntime SourceUnlockUnlocked

def evaluate (input : Input) : SourceUnlockUnlocked.Output :=
  CWE.LockProgressRuntime.runSchedule .ordered input.request input.schedule input.initial input.history

def mapState (change : Machine → Machine) : Outcome → Outcome
  | .executed state => .executed (change state)
  | .error reason state => .error reason (state.map change)

def changeOutput (change : Input → SourceUnlockUnlocked.Output → SourceUnlockUnlocked.Output) : Code :=
  { ordered with perform := fun input => capture .ordered input (change input (evaluate input)) }
def changeInput (change : Input → Input) : Code :=
  { ordered with perform := fun input => capture .ordered input (evaluate (change input)) }

def doubleReleaseInsteadOfOrdered : Code := SourceUnlockUnlocked.doubleRelease
def twoRoundsInsteadOfOrdered : Code := SourceUnlockUnlocked.twoRounds
def eraseInitialTrace : Code := changeInput (fun input =>
  { input with initial := { input.initial with trace := [] } })
def eraseAudit : Code := changeOutput (fun _ output => { output with audit := [] })
def erasePriorAudit : Code := changeInput (fun input => { input with history := [] })
def dropRetainedState : Code := changeOutput (fun _ output =>
  { output with outcome := match output.outcome with
    | .executed state => .executed state | .error reason _ => .error reason none })
def clearFailure : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with failure := none }) output.outcome })
def eraseTrace : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with trace := [] }) output.outcome })
def clearPartialState : Code := changeOutput (fun input output =>
  { output with outcome := mapState (fun _ => input.initial) output.outcome })
def resetClock : Code := changeInput (fun input =>
  { input with initial := { input.initial with clock := 0 } })
def rewriteOccurrence : Code := changeInput (fun input =>
  { input with request := { input.request with occurrence := input.request.occurrence + 1 } })
def rewriteCells : Code := changeInput (fun input =>
  { input with initial := { input.initial with primaryMutex :=
    { input.initial.primaryMutex with cells :=
      { input.initial.primaryMutex.cells with primary := input.initial.primaryMutex.cells.primary + 100 } } } })
def unknownActorAsNoop : Code := changeInput (fun input =>
  { input with schedule := input.schedule.filter (fun actor => actor < 2) })
def skipFirstCall : Code := changeInput (fun input => { input with schedule := input.schedule.tail })
def denyAll : Code := changeOutput (fun input _ =>
  ⟨.error .inactiveParticipant (some { input.initial with failure := some .inactiveParticipant }),
    input.history ++ [⟨⟨some input.request.occurrence,some input.initial.clock,none,
      .error .inactiveParticipant⟩,none,none⟩]⟩)

def unknownOwnerAsFree : Code := { ordered with observeOwnership := fun request _ _ _ history =>
  (.ok true,history ++ [(request.occurrence,.ok ())]) }
def dropOwnershipLog : Code := { ordered with observeOwnership := fun request state resource observed _ =>
  (CWE.UnlockUnlocked.interpretOwnership request state resource observed,[]) }
def unknownExecutionAsSuccess : Code := { ordered with observeExecution := fun request schedule runtimeHistory _ history =>
  (.ok (CWE.LockProgressRuntime.perform .ordered (some request) schedule runtimeHistory),
    history ++ [(request.occurrence,.observed)]) }

/-- This changes identity only. Its actual original Output remains identical. -/
def labelOnly : Code :=
  { ordered with
    program := .doubleRelease
    perform := fun input => capture .doubleRelease input (evaluate input) }

end SourceUnlockUnlockedMutants
