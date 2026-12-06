/-! Deliberate negative implementations. These are neither fallback behavior
nor alternate execution paths selected by the original runtime. -/
namespace SourceCheckUseMutants

open CWE CWE.CheckUseRuntime SourceCheckUse

def uncheckedInsteadOfRechecked (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform .unchecked input.events input.initial)

def recheckedInsteadOfUnchecked (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform .rechecked input.events input.initial)

def skipCheck (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events.tail input.initial)

def skipRebind (input : Input) : Observation :=
  let events := input.events.filter (fun event => match event with | .rebind _ _ => false | _ => true)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def rewriteDesignation (input : Input) : Observation :=
  let events := input.events.map (fun event => match event with | .use .secondary => .use .primary | other => other)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def dropError (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with error := none }

def dropFailure (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with failure := none } }

def dropUses (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with uses := [] } }

def eraseTrace (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with state := { actual.state with trace := [] } }

def eraseInitialTrace (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events { input.initial with trace := [] })

def eraseRemaining (input : Input) : Observation :=
  let actual := CWE.CheckUseRuntime.perform input.mode input.events input.initial
  capture input { actual with remaining := [] }

def continueAfterFailure (input : Input) : Observation :=
  let state := CWE.RaceExecution.execute (CWE.CheckUseRuntime.activeStep input.mode) input.events input.initial
  capture input ⟨state, none, []⟩

def unknownPrimitiveAsNoop (input : Input) : Observation :=
  let events := input.events.filter (fun event => match event with | .unsupported _ => false | _ => true)
  capture input (CWE.CheckUseRuntime.perform input.mode events input.initial)

def inventTicket (input : Input) : Observation :=
  let initial := { input.initial with ticket := some ⟨input.initial.clock, .primary, .ownedByUser⟩ }
  capture input (CWE.CheckUseRuntime.perform input.mode input.events initial)

def resetClock (input : Input) : Observation :=
  capture input (CWE.CheckUseRuntime.perform input.mode input.events { input.initial with clock := 0 })

def alterSourceMode (input : Input) : Observation :=
  capture { input with mode := .rechecked } (CWE.CheckUseRuntime.perform input.mode input.events input.initial)

end SourceCheckUseMutants
