import Vulnology.CWE.SignalRaceCWE364
import Vulnology.CWE.RaceExecution

/-! A closed activation-stack signal language. Delivery pushes an actual
handler activation; return resumes its saved continuation. Shared operations,
observations, transfers and counted effects are recorded only when executed.
Guards/masking may block before those actions. Error reports retain effects.
This is an approved finite semantics, not a C/POSIX implementation. -/
namespace CWE.SignalRaceRuntime

inductive Handler where | first | second deriving DecidableEq
inductive Signal where | first | second deriving DecidableEq
inductive Resource where | primary | secondary deriving DecidableEq
inductive Context where | frame (activation : Nat) | escape (target : Nat) deriving DecidableEq
inductive Assumption where | stableResource deriving DecidableEq
inductive Origin where | regular | handler (handler : Handler) (signal : Signal) deriving DecidableEq
inductive EntryPolicy where | unrestricted | assertOnce | guardOnce deriving DecidableEq
inductive ReturnPolicy where | mustResume | mayEscape deriving DecidableEq
inductive Operation where
  | localAction
  | beginShared (resource : Resource)
  | finishShared (resource : Resource)
  | observe (resource : Resource)
  | guardedObserve (resource : Resource)
  | atomic (resource : Resource)
  | onceEffect (resource : Resource)
  | setFlag (resource : Resource)
  | mask | unmask | returnToCaller
  | jump (destination : Context)
  | unsupported (opcode : Nat)
  deriving DecidableEq
structure Config where
  scope : Nat
  firstSignal : Option Handler
  secondSignal : Option Handler
  firstCode : List Operation
  secondCode : List Operation
  regularCode : List Operation
  firstEntry : EntryPolicy
  secondEntry : EntryPolicy
  firstOnceEffect : Option Resource
  secondOnceEffect : Option Resource
  returnPolicy : ReturnPolicy
  deriving DecidableEq
def Config.association (config : Config) : Signal → Option Handler
  | .first => config.firstSignal | .second => config.secondSignal
def Config.code (config : Config) : Handler → List Operation
  | .first => config.firstCode | .second => config.secondCode
def Config.entryPolicy (config : Config) : Handler → EntryPolicy
  | .first => config.firstEntry | .second => config.secondEntry
def Config.onceEffect (config : Config) : Handler → Option Resource
  | .first => config.firstOnceEffect | .second => config.secondOnceEffect
structure Frame where
  activation : Nat
  origin : Origin
  code : List Operation
  returnTo : Option Context
  deriving DecidableEq
structure Work where
  owner : Context
  resource : Resource
  deriving DecidableEq
structure Entry where
  invocation : Nat
  handler : Handler
  signal : Signal
  interrupted : Context
  scope : Nat
  deriving DecidableEq
structure Action where
  activation : Nat
  origin : Origin
  operation : Operation
  scope : Nat
  deriving DecidableEq
structure Observation where
  activation : Nat
  resource : Resource
  value : Nat
  deriving DecidableEq
structure Transfer where
  activation : Nat
  destination : Context
  deriving DecidableEq
inductive Event where | deliver (signalId : Nat) | run (activation : Nat) | unsupported (opcode : Nat) deriving DecidableEq
inductive Failure where
  | unknownSignal | unregisteredSignal | noActiveFrame | wrongActivation | unsupportedPrimitive
  | noSavedContinuation | unknownContinuation | missingWork
  | inconsistentObservation | nonReentrantEntry | returnContractViolation
  | entryLimitExceeded | effectLimitExceeded
  deriving DecidableEq
inductive Status where | advanced | blocked | finished | error (reason : Failure) deriving DecidableEq
structure Machine where
  frames : List Frame
  working : List Work
  primary : Nat
  secondary : Nat
  primaryFlag : Bool
  secondaryFlag : Bool
  atomics : Nat
  locals : Nat
  masked : Bool
  nextInvocation : Nat
  entries : List Entry
  actions : List Action
  observations : List Observation
  transfers : List Transfer
  escaped : Option Nat
  clock : Nat
  trace : List (Nat × Event × Status)
  failure : Option Failure
  deriving DecidableEq

def initial (config : Config) : Machine :=
  ⟨[⟨0, .regular, config.regularCode, none⟩], [], 0, 0, false, false, 0, 0, false, 1,
    [], [], [], [], none, 0, [], none⟩
def Machine.read (state : Machine) : Resource → Nat
  | .primary => state.primary | .secondary => state.secondary
def Machine.write (state : Machine) (resource : Resource) (value : Nat) : Machine :=
  match resource with | .primary => { state with primary := value } | .secondary => { state with secondary := value }
def Machine.flag (state : Machine) (resource : Resource) : Machine :=
  match resource with | .primary => { state with primaryFlag := true } | .secondary => { state with secondaryFlag := true }
def busy (state : Machine) (resource : Resource) : Bool :=
  state.working.any (fun work => decide (work.resource = resource))
def entryCount (state : Machine) (scope : Nat) (handler : Handler) : Nat :=
  (state.entries.filter (fun entry => decide (entry.scope = scope ∧ entry.handler = handler))).length
def effectCount (state : Machine) (scope : Nat) (handler : Handler) (resource : Resource) : Nat :=
  (state.actions.filter (fun action => decide (
    action.scope = scope ∧ (action.origin = .handler handler .first ∨ action.origin = .handler handler .second) ∧ action.operation = .onceEffect resource))).length

def decodeSignal : Nat → Except Failure Signal
  | 0 => .ok .first | 1 => .ok .second | _ => .error .unknownSignal
def signalId : Signal → Nat | .first => 0 | .second => 1
def resumeAt (activation : Nat) : List Frame → Option (List Frame)
  | [] => none
  | frame :: rest => if frame.activation = activation then some (frame :: rest) else resumeAt activation rest

def record (before after : Machine) (event : Event) (status : Status) : Machine :=
  { after with
    clock := before.clock + 1
    trace := before.trace ++ [(before.clock, event, status)]
    failure := match status with | .error reason => some reason | _ => none }

def executeOperation (config : Config) (state : Machine) (frame : Frame) (rest : List Frame)
    (operation : Operation) (remaining : List Operation) : Status × Machine :=
  let progressed := { state with frames := { frame with code := remaining } :: rest }
  let commit (after : Machine) : Machine :=
    { after with actions := state.actions ++ [⟨frame.activation, frame.origin, operation, config.scope⟩] }
  let successful (after : Machine) : Status × Machine := (.advanced, commit after)
  let afterFailure (reason : Failure) (after : Machine) : Status × Machine := (.error reason, commit after)
  match operation with
  | .unsupported _ => (.error .unsupportedPrimitive, state)
  | .localAction => successful { progressed with locals := state.locals + 1 }
  | .mask => successful { progressed with masked := true }
  | .unmask => successful { progressed with masked := false }
  | .atomic resource =>
    let after := progressed.write resource (state.read resource + 1)
    successful { after with atomics := state.atomics + 1 }
  | .setFlag resource => successful (progressed.flag resource)
  | .beginShared resource =>
    let after := (progressed.write resource (state.read resource + 1))
    let after := { after with working := state.working ++ [⟨.frame frame.activation, resource⟩] }
    if busy state resource then afterFailure .nonReentrantEntry after else successful after
  | .finishShared resource =>
    if (⟨.frame frame.activation, resource⟩ : Work) ∈ state.working then
      let after := progressed.write resource (state.read resource + 1)
      successful { after with
        working := state.working.filter (fun work => decide (work ≠ ⟨.frame frame.activation, resource⟩)) }
    else (.error .missingWork, state)
  | .observe resource | .guardedObserve resource =>
    if operation = .guardedObserve resource ∧ busy state resource = true then (.blocked, state)
    else
      let after := { progressed with observations := state.observations ++ [⟨frame.activation, resource, state.read resource⟩] }
      if busy state resource then afterFailure .inconsistentObservation after else successful after
  | .onceEffect resource =>
    let after := progressed.write resource (state.read resource + 1)
    match frame.origin with
    | .regular => successful after
    | .handler handler _ =>
      if config.onceEffect handler = some resource ∧ 0 < effectCount state config.scope handler resource then
        afterFailure .effectLimitExceeded after
      else successful after
  | .returnToCaller =>
    match frame.returnTo with
    | none => (.error .noSavedContinuation, state)
    | some (.escape _) => (.error .unknownContinuation, state)
    | some (.frame activation) =>
      match rest with
      | [] => (.error .unknownContinuation, state)
      | caller :: _ =>
        if caller.activation ≠ activation then (.error .unknownContinuation, state)
        else successful { progressed with frames := rest }
  | .jump destination =>
    let transfer (after : Machine) : Status × Machine :=
      let after := { after with transfers := state.transfers ++ [⟨frame.activation, destination⟩] }
      if config.returnPolicy = .mustResume ∧ frame.returnTo ≠ some destination then
        afterFailure .returnContractViolation after
      else successful after
    match destination with
    | .escape target => transfer { progressed with frames := [], escaped := some target }
    | .frame activation =>
      match resumeAt activation rest with
      | none => (.error .unknownContinuation, state)
      | some frames => transfer { progressed with frames := frames }

def activeStep (config : Config) (state : Machine) (event : Event) : Machine :=
  let complete (status : Status) (after : Machine) := record state after event status
  match event with
  | .unsupported _ => complete (.error .unsupportedPrimitive) state
  | .deliver rawSignal =>
    match decodeSignal rawSignal with
    | .error reason => complete (.error reason) state
    | .ok signal =>
      match config.association signal with
      | none => complete (.error .unregisteredSignal) state
      | some handler =>
        if state.masked then complete .blocked state
        else if config.entryPolicy handler = .guardOnce ∧ 0 < entryCount state config.scope handler then complete .blocked state
        else match state.frames with
        | [] => complete (.error .noActiveFrame) state
        | caller :: _ =>
          let activation := state.nextInvocation
          let interrupted := Context.frame caller.activation
          let after := { state with
            frames := ⟨activation, .handler handler signal, config.code handler, some interrupted⟩ :: state.frames
            nextInvocation := activation + 1
            entries := state.entries ++ [⟨activation, handler, signal, interrupted, config.scope⟩] }
          if config.entryPolicy handler = .assertOnce ∧ 0 < entryCount state config.scope handler then
            complete (.error .entryLimitExceeded) after
          else complete .advanced after
  | .run activation =>
    match state.frames with
    | [] => complete (.error .noActiveFrame) state
    | frame :: rest =>
      if frame.activation ≠ activation then complete (.error .wrongActivation) state
      else match frame.code with
      | [] => complete .finished state
      | operation :: remaining =>
        let output := executeOperation config state frame rest operation remaining
        complete output.1 output.2

def step (config : Config) (state : Machine) (event : Event) : Machine :=
  match state.failure with | some _ => state | none => activeStep config state event
abbrev Step (config : Config) := RaceExecution.Step (step config)
abbrev execute (config : Config) := RaceExecution.execute (step config)
abbrev perform (config : Config) := RaceExecution.perform (step config) Machine.failure
abbrev history (config : Config) := TransitionSystem.History.record (step config)

end CWE.SignalRaceRuntime
