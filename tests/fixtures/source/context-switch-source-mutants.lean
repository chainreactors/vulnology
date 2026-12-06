/-! Deliberate source-preservation controls. Safe atomic/inaccessible programs
remain valid in their own right; replacing a fixed bound program is a different
execution. No mutation here is a production fallback. -/
namespace SourceContextSwitchMutants

open CWE CWE.ContextSwitchRuntime SourceContextSwitch

def alterOutput (change : Input → Output → Output) : Code :=
  {bound with
    perform := fun input =>
      let actual := bound.perform input
      {actual with evaluation := change input actual.evaluation}}

def runChanged (change : Input → Input) : Code :=
  {bound with
    perform := fun input =>
      let changed := change input
      capture .bound input (CWE.ContextSwitchRuntime.perform .bound changed.events changed.initial)}

def exposedInsteadOfBound : Code := exposed
def atomicInsteadOfBound : Code := atomic

def otherContext : CWE.ContextSwitchRuntime.Context → CWE.ContextSwitchRuntime.Context
  | .trusted => .peer | .untrusted => .untrusted | .peer => .peer
def rewriteTarget : Code := runChanged fun input =>
  {input with events := input.events.map (fun event => match event with
    | .beginSwitch occurrence target => .beginSwitch occurrence (otherContext target)
    | .request occurrence context => .request occurrence (otherContext context)
    | .finishSwitch occurrence => .finishSwitch occurrence
    | .unsupported opcode => .unsupported opcode)}

def rewriteOccurrence : Code := runChanged fun input =>
  {input with events := input.events.map (fun event => match event with
    | .request occurrence context => .request (occurrence + 1) context
    | .beginSwitch occurrence target => .beginSwitch occurrence target
    | .finishSwitch occurrence => .finishSwitch occurrence
    | .unsupported opcode => .unsupported opcode)}

def dropError : Code := alterOutput fun _ actual => {actual with error := none}
def dropFailure : Code := alterOutput fun _ actual => {actual with state := {actual.state with failure := none}}
def dropProposals : Code := alterOutput fun _ actual => {actual with state := {actual.state with proposals := []}}
def eraseTrace : Code := alterOutput fun _ actual => {actual with state := {actual.state with trace := []}}
def eraseInitialTrace : Code := runChanged fun input => {input with initial := {input.initial with trace := []}}
def eraseRemaining : Code := alterOutput fun _ actual => {actual with remaining := []}

def continueAfterFailure : Code :=
  {bound with
    perform := fun input =>
      capture .bound input
        ⟨CWE.RaceExecution.execute (CWE.ContextSwitchRuntime.activeStep .bound) input.events input.initial,none,[]⟩}

def unknownPrimitiveAsNoop : Code := runChanged fun input =>
  {input with events := input.events.filter (fun event => match event with
    | .beginSwitch _ _ | .finishSwitch _ | .request _ _ => true
    | .unsupported _ => false)}

def inventPending : Code := runChanged fun input =>
  {input with initial := {input.initial with pending := some ⟨80,input.initial.authority,input.initial.presented⟩}}
def resetClock : Code := runChanged fun input => {input with initial := {input.initial with clock := 0}}

def alterSourceIdentity : Code :=
  {bound with
    perform := fun input =>
      let changed := {input with initial := {input.initial with clock := 0}}
      capture .bound changed (CWE.ContextSwitchRuntime.perform .bound changed.events changed.initial)}

def clearPartialState : Code := alterOutput fun input actual =>
  match actual.error with | none => actual | some _ => {actual with state := input.initial}

def deniedStep (state : Machine) (event : Event) : Machine :=
  record state state event (.error .inaccessible)
def denyAll : Code where
  program := .bound
  step := deniedStep
  perform := fun input => capture .bound input
    (CWE.RaceExecution.perform deniedStep Machine.failure input.events input.initial)

def eraseOccurrenceHistory : Code := runChanged fun input => {input with initial := {input.initial with begun := []}}

/-- Output is exactly unchanged. This is solely an identity-contract rejection,
never counted as an accepted actual-execution counterexample. -/
def labelOnly : Code :=
  {bound with
    program := .exposed
    perform := fun input =>
      let actual := bound.perform input
      {actual with program := .exposed}}

end SourceContextSwitchMutants
