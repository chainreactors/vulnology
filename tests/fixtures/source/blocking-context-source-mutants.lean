/-! Controls intentionally change the complete original result or observations.
Identity-only controls retain equal original Output and are rejection-only. -/
namespace SourceBlockingContextMutants

open CWE CWE.SynchronizationRuntime CWE.BlockingContext SourceBlockingContext

def evaluate (input : Input) : SourceBlockingContext.Output :=
  CWE.SynchronizationRuntime.runSchedule .atomic input.request input.schedule input.initial input.history
def mapState (change : Machine → Machine) : Outcome → Outcome
  | .executed state => .executed (change state)
  | .error reason state => .error reason (state.map change)
def changeOutput (change : Input → SourceBlockingContext.Output → SourceBlockingContext.Output) : Code :=
  { atomic with perform := fun input => capture .atomic input (change input (evaluate input)) }
def changeInput (change : Input → Input) : Code :=
  { atomic with perform := fun input => capture .atomic input (evaluate (change input)) }

def synchronousInsteadOfAtomic : Code := SourceBlockingContext.synchronous
def noLockInsteadOfAtomic : Code := SourceBlockingContext.noLock
def eraseInitialTrace : Code := changeInput (fun input =>
  { input with initial := { input.initial with trace := [] } })
def eraseAudit : Code := changeOutput (fun _ output => { output with audit := [] })
def erasePriorAudit : Code := changeInput (fun input => { input with history := [] })
def dropRetainedState : Code := changeOutput (fun _ output =>
  { output with outcome := match output.outcome with
    | .executed state => .executed state | .error reason _ => .error reason none })
def erasePreexistingFailure : Code := changeInput (fun input =>
  { input with initial := { input.initial with failure := none } })
def eraseTrace : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with trace := [] }) output.outcome })
def clearPartialState : Code := changeOutput (fun input output =>
  { output with outcome := mapState (fun _ => input.initial) output.outcome })
def resetClock : Code := changeInput (fun input =>
  { input with initial := { input.initial with clock := 0 } })
def rewriteOccurrence : Code := changeInput (fun input =>
  { input with request := { input.request with occurrence := input.request.occurrence + 1 } })
def rewriteCells : Code := changeInput (fun input =>
  { input with initial := { input.initial with cells :=
    { input.initial.cells with primary := input.initial.cells.primary + 100 } } })
def unknownActorAsNoop : Code := changeInput (fun input =>
  { input with schedule := input.schedule.filter (fun actor => actor < 2) })
def skipFirstCall : Code := changeInput (fun input => { input with schedule := input.schedule.tail })
def denyAll : Code := changeOutput (fun input _ =>
  ⟨.error .inactiveParticipant (some { input.initial with failure := some .inactiveParticipant }),
    input.history ++ [⟨some input.request.occurrence,some input.initial.clock,none,.error .inactiveParticipant⟩]⟩)

def unknownDesignAsApproved : Code := { atomic with observeDesign := fun occurrence design _ history =>
  (.ok design,history ++ [(occurrence,.ok ())]) }
def dropDesignLog : Code := { atomic with observeDesign := fun _ design observed _ =>
  (CWE.BlockingContext.interpretDesign design observed,[]) }
def unknownExecutionAsSuccess : Code := { atomic with observeExecution := fun request schedule runtimeHistory _ history =>
  (.ok (CWE.SynchronizationRuntime.perform .atomic (some request) schedule runtimeHistory),
    history ++ [(request.occurrence,.observed)]) }

def labelOnly : Code :=
  { atomic with
    program := .reference
    perform := fun input => capture .reference input (evaluate input) }
def workerLabelOnly : Code :=
  { atomic with
    perform := fun input =>
      let design := input.design
      capture .atomic { input with design := { design with placement := .worker } } (evaluate input) }

end SourceBlockingContextMutants
