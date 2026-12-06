import Vulnology.CWE.FileAccessInterpretation

/-! A receipt facet over the one canonical FileAccessRuntime. Capture always
executes evaluate false with the complete original Request. Reconstruction
uses its run/step/observe operations; no filesystem or command evaluator is
introduced. Scope metadata is independent and captured before inspection. -/
namespace CWE.ControlSphereFileRuntime

abbrev Resource := FileAccessRuntime.Resource
inductive Behavior where
  | open | read | list | placementAvailability
  deriving DecidableEq, BEq
structure BoundaryKey where
  command : Nat
  rawEvent : Nat
  deriving DecidableEq, BEq
structure SelectionKey where
  boundary : BoundaryKey
  sphere : Nat
  deriving DecidableEq, BEq
inductive SphereInterpretation where
  | actorGroup | unsupported (tag : Nat)
  deriving DecidableEq, BEq
structure IntentKey where
  boundary : BoundaryKey
  sphere : Nat
  actor : Nat
  path : FileInformationRuntime.Path
  node : Nat
  behavior : Behavior
  deriving DecidableEq, BEq
/-- This frontend's independent reference is path/object based at one original
command/raw boundary. It is not a replacement for the existing file policy. -/
structure Context where
  spheres : List (Nat × SphereInterpretation)
  membership : List ((BoundaryKey × Nat × Nat) × Bool)
  intent : List (IntentKey × Bool)
  deriving DecidableEq

structure Captured where
  request : FileAccessRuntime.Request
  original : Option Context
  result : FileAccessRuntime.Result
  actual : FileAccessRuntime.evaluate false request = result

def capture (request : FileAccessRuntime.Request) (original : Option Context) : Captured :=
  ⟨request,original,FileAccessRuntime.evaluate false request,rfl⟩

/-- The public call has no operation/handler parameter. Canonical redaction
and append-only auditing are reused without changing either trace. -/
def execute (request : FileAccessRuntime.Request) (original : Option Context)
    (history : List FileAccessRuntime.Audit) : Captured × List FileAccessRuntime.Audit :=
  let performed := FileAccessRuntime.execute (FileAccessRuntime.evaluate false) request history
  (⟨request,original,performed.1,rfl⟩,performed.2)

inductive Failure where
  | runtime (reason : FileAccessRuntime.Failure)
  | unknownCommand | unknownRawEvent
  | unreachedCommand (reason : FileAccessRuntime.Failure)
  | commandFailed (reason : FileAccessRuntime.Failure)
  | inconsistentResult | inconsistentPrefix | inconsistentVersion
  | inconsistentEventBlock | inconsistentResource | inconsistentActor
  | unsupportedCommand | unsupportedRaw
  | unknownContext | unknownSphere | ambiguousSphere | unsupportedSphere (tag : Nat)
  | unknownMembership | ambiguousMembership | notSphereMember
  | unknownIntent | ambiguousIntent
  deriving DecidableEq
inductive InspectionStage where
  | input | prefix | command | rawEvent | sphere | membership | intent
  deriving DecidableEq
structure RawData where
  resource : Resource
  actor : Nat
  behavior : Behavior
  availability : FileInformationRuntime.Availability
  deriving DecidableEq
structure FrameData where
  command : FileInformationRuntime.Command
  before : FileAccessRuntime.State
  after : FileAccessRuntime.State
  deriving DecidableEq
structure RawProgress where
  frame : FrameData
  raw : FileInformationRuntime.Event
  block : List FileAccessRuntime.Event
  data : RawData
  deriving DecidableEq
/-- Inspection progress only: these are immutable canonical receipts, never
an execution machine. Missing progress never supplies a semantic model. -/
inductive Progress where
  | input
  | prefix (result : FileAccessRuntime.Result)
  | selected (command : FileInformationRuntime.Command) (before : FileAccessRuntime.State)
      (result : Except FileAccessRuntime.Failure FileAccessRuntime.State)
  | raw (frame : FrameData) (event : FileInformationRuntime.Event) (block : List FileAccessRuntime.Event)
  | reference (receipt : RawProgress) (stage : InspectionStage)
def Progress.stage : Progress → InspectionStage
  | .input => .input | .prefix _ => .prefix | .selected _ _ _ => .command
  | .raw _ _ _ => .rawEvent | .reference _ stage => stage
abbrev Inspection := EStateM Failure Progress
def fromRuntime (operation : Except FileAccessRuntime.Failure Value) : Inspection Value :=
  ofExcept (operation.mapError Failure.runtime)

/-- Reuse Execution only after its original inputs have been admitted. The
outer Captured still preserves every missing-input canonical failure. -/
structure Bound (captured : Captured) where
  execution : FileAccessRuntime.Execution
  requestBound : execution.request = captured.request
  resultBound : execution.result = captured.result
  fixed : execution.protect = false
  store : FileInformationRuntime.Store
  storeBound : captured.request.store = some store

def bindInputs (captured : Captured) : Inspection (Bound captured) := do
  match hs : captured.request.store with
  | none => throw (.runtime (.file .unknownStore))
  | some store =>
      match hp : captured.request.policy with
      | none => throw (.runtime (.file .unknownPolicy))
      | some policy =>
          match ha : captured.request.actor with
          | none => throw (.runtime (.file .unknownActor))
          | some actor =>
              pure ⟨⟨false,captured.request,policy,actor,captured.result,hp,ha,captured.actual⟩,
                rfl,rfl,rfl,store,hs⟩

structure Frame (captured : Captured) (key : BoundaryKey) where
  bound : Bound captured
  command : FileInformationRuntime.Command
  before : FileAccessRuntime.State
  after : FileAccessRuntime.State
  commandAt : captured.request.commands[key.command]? = some command
  split : captured.request.commands = captured.request.commands.take key.command ++
    command :: captured.request.commands.drop (key.command + 1)
  prefixActual : FileAccessRuntime.run false bound.execution.policy bound.execution.actor
    (FileAccessRuntime.initial bound.store) (captured.request.commands.take key.command) = ⟨before,.done⟩
  stepActual : FileAccessRuntime.step false bound.execution.policy bound.execution.actor before command = .ok after
  suffixActual : FileAccessRuntime.run false bound.execution.policy bound.execution.actor after
    (captured.request.commands.drop (key.command + 1)) = captured.result
  beforeVersion : before.version = key.command
  afterVersion : after.version = key.command + 1
  rawExtends : before.files.trace ++ after.files.trace.drop before.files.trace.length = after.files.trace
  derivedExtends : before.trace ++ after.trace.drop before.trace.length = after.trace
def Frame.data (frame : Frame captured key) : FrameData := ⟨frame.command,frame.before,frame.after⟩
def Frame.rawEvents (frame : Frame captured key) : List FileInformationRuntime.Event :=
  frame.after.files.trace.drop frame.before.files.trace.length
def Frame.events (frame : Frame captured key) : List FileAccessRuntime.Event :=
  frame.after.trace.drop frame.before.trace.length

def frameAt (captured : Captured) (key : BoundaryKey) : Inspection (Frame captured key) := do
  let bound ← bindInputs captured
  let command : { command : FileInformationRuntime.Command //
      captured.request.commands[key.command]? = some command } ←
    match selected : captured.request.commands[key.command]? with
    | none => throw .unknownCommand
    | some command => pure (⟨command,selected⟩ : { command : FileInformationRuntime.Command //
        captured.request.commands[key.command]? = some command })
  let preceding := FileAccessRuntime.run false bound.execution.policy bound.execution.actor
    (FileAccessRuntime.initial bound.store) (captured.request.commands.take key.command)
  set (Progress.prefix preceding)
  match preceding.outcome with
  | .error reason =>
      if preceding != captured.result then throw .inconsistentResult
      throw (.unreachedCommand reason)
  | .done =>
      let before := preceding.state
      let selected := FileAccessRuntime.step false bound.execution.policy bound.execution.actor before command.1
      set (Progress.selected command.1 before selected)
      match stepActual : FileAccessRuntime.step false bound.execution.policy bound.execution.actor before command.1 with
      | .error reason =>
          let stopped : FileAccessRuntime.Result :=
            ⟨{before with trace := before.trace ++ [.failed reason]},.error reason⟩
          if stopped != captured.result then throw .inconsistentResult
          throw (.commandFailed reason)
      | .ok after =>
          if split : captured.request.commands = captured.request.commands.take key.command ++
              command.1 :: captured.request.commands.drop (key.command + 1) then
            if prefixActual : FileAccessRuntime.run false bound.execution.policy bound.execution.actor
                (FileAccessRuntime.initial bound.store) (captured.request.commands.take key.command) = ⟨before,.done⟩ then
              if suffixActual : FileAccessRuntime.run false bound.execution.policy bound.execution.actor after
                  (captured.request.commands.drop (key.command + 1)) = captured.result then
                if beforeVersion : before.version = key.command then
                  if afterVersion : after.version = key.command + 1 then
                    if rawExtends : before.files.trace ++ after.files.trace.drop before.files.trace.length = after.files.trace then
                      if derivedExtends : before.trace ++ after.trace.drop before.trace.length = after.trace then
                        pure ⟨bound,command.1,before,after,command.2,split,prefixActual,stepActual,
                          suffixActual,beforeVersion,afterVersion,rawExtends,derivedExtends⟩
                      else throw .inconsistentPrefix
                    else throw .inconsistentPrefix
                  else throw .inconsistentVersion
                else throw .inconsistentVersion
              else throw .inconsistentResult
            else throw .inconsistentPrefix
          else throw .inconsistentPrefix

def checkResource (frame : Frame captured key) (resource : Resource) : Except Failure Unit := do
  if resource.version ≠ frame.after.version ∨ resource.snapshot ≠ frame.after.files.store then
    throw .inconsistentResource
  if !(resource.snapshot.any fun node => decide (node = resource.node)) then throw .inconsistentResource

def artifactResource (frame : Frame captured key) (artifact : FileInformationRuntime.Artifact) :
    Except Failure Resource :=
  (FileAccessRuntime.actualResource frame.bound.execution.policy frame.after.version
    frame.after.files.store artifact).mapError Failure.runtime

/-- Decode only one exact raw block. The existing observer is responsible for
actual resources. Placement capability remains distinct from completed reads. -/
def decode (frame : Frame captured key) (raw : FileInformationRuntime.Event)
    (block : List FileAccessRuntime.Event) : Except Failure RawData := do
  let actor := frame.bound.execution.actor
  match frame.command,raw with
  | .open _ number,.opened handle =>
      if handle.number != number then throw .inconsistentResource
      let target ← ((FileInformationRuntime.resolve frame.bound.execution.policy.files
        frame.after.files.store handle.path).mapError FileAccessRuntime.Failure.file).mapError Failure.runtime
      if target.node.id != handle.node ∨ target.canonical != handle.path then throw .inconsistentResource
      let resource : Resource := ⟨frame.after.version,frame.after.files.store,target.canonical,target.node⟩
      checkResource frame resource
      if block != [.file raw,.accessible resource actor] then throw .inconsistentEventBlock
      pure ⟨resource,actor,.open,.available⟩
  | .read _,.read reader artifact =>
      if reader != actor then throw .inconsistentActor
      let resource ← artifactResource frame artifact
      checkResource frame resource
      if block != [.file raw,.accessible resource actor] then throw .inconsistentEventBlock
      pure ⟨resource,actor,.read,.available⟩
  | .list _,.listed reader artifact =>
      if reader != actor then throw .inconsistentActor
      let resource ← artifactResource frame artifact
      checkResource frame resource
      if resource.node.body != .directory then throw .inconsistentResource
      if block != [.file raw,.accessible resource actor,.indexed resource actor (FileAccessRuntime.children resource)] then
        throw .inconsistentEventBlock
      pure ⟨resource,actor,.list,.available⟩
  | .write _ _,.placed artifact snapshot availability _
  | .create _ _ _ _,.placed artifact snapshot availability _ =>
      if snapshot != frame.after.files.store then throw .inconsistentResource
      let resource ← artifactResource frame artifact
      checkResource frame resource
      match availability with
      | .available =>
          if block != [.file raw,.accessible resource actor] then throw .inconsistentEventBlock
      | .blocked reason =>
          match reason with
          | .denied | .sourceProtected =>
              if block != [.file raw] then throw .inconsistentEventBlock
          | _ => throw .unsupportedRaw
      pure ⟨resource,actor,.placementAvailability,availability⟩
  | .execute _ _,_ | .include _ _,_ => throw .unsupportedCommand
  | _,_ => throw .unsupportedRaw

structure RawObservation (captured : Captured) (key : BoundaryKey) where
  frame : Frame captured key
  raw : FileInformationRuntime.Event
  block : List FileAccessRuntime.Event
  prefixEffects : List FileAccessRuntime.Event
  suffixEffects : List FileAccessRuntime.Event
  data : RawData
  rawAt : frame.rawEvents[key.rawEvent]? = some raw
  prefixObserved : FileAccessRuntime.observeAll frame.bound.execution.policy frame.bound.execution.actor
    frame.after.version frame.after.files.store (frame.rawEvents.take key.rawEvent) = .ok prefixEffects
  selectedObserved : FileAccessRuntime.observe frame.bound.execution.policy frame.bound.execution.actor
    frame.after.version frame.after.files.store raw = .ok block
  suffixObserved : FileAccessRuntime.observeAll frame.bound.execution.policy frame.bound.execution.actor
    frame.after.version frame.after.files.store (frame.rawEvents.drop (key.rawEvent + 1)) = .ok suffixEffects
  blockExact : frame.events = prefixEffects ++ block ++ suffixEffects
  decoded : decode frame raw block = .ok data
def RawObservation.progress (observation : RawObservation captured key) : RawProgress :=
  ⟨observation.frame.data,observation.raw,observation.block,observation.data⟩

def rawAt (captured : Captured) (key : BoundaryKey) : Inspection (RawObservation captured key) := do
  let frame ← frameAt captured key
  let raw : { raw : FileInformationRuntime.Event // frame.rawEvents[key.rawEvent]? = some raw } ←
    match actual : frame.rawEvents[key.rawEvent]? with
    | none => throw .unknownRawEvent
    | some raw => pure (⟨raw,actual⟩ : { event : FileInformationRuntime.Event //
        frame.rawEvents[key.rawEvent]? = some event })
  match prefixObserved : FileAccessRuntime.observeAll frame.bound.execution.policy frame.bound.execution.actor
      frame.after.version frame.after.files.store (frame.rawEvents.take key.rawEvent) with
  | .error reason => throw (.runtime reason)
  | .ok prefixEffects =>
      match selectedObserved : FileAccessRuntime.observe frame.bound.execution.policy frame.bound.execution.actor
          frame.after.version frame.after.files.store raw.1 with
      | .error reason => throw (.runtime reason)
      | .ok block =>
          set (Progress.raw frame.data raw.1 block)
          match suffixObserved : FileAccessRuntime.observeAll frame.bound.execution.policy frame.bound.execution.actor
              frame.after.version frame.after.files.store (frame.rawEvents.drop (key.rawEvent + 1)) with
          | .error reason => throw (.runtime reason)
          | .ok suffixEffects =>
              if blockExact : frame.events = prefixEffects ++ block ++ suffixEffects then
                match decoded : decode frame raw.1 block with
                | .error reason => throw reason
                | .ok data =>
                    let observation : RawObservation captured key :=
                      ⟨frame,raw.1,block,prefixEffects,suffixEffects,data,raw.2,
                        prefixObserved,selectedObserved,suffixObserved,blockExact,decoded⟩
                    set (Progress.reference observation.progress InspectionStage.sphere)
                    pure observation
              else throw .inconsistentEventBlock

end CWE.ControlSphereFileRuntime
