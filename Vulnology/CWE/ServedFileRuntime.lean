import Vulnology.CWE.ServedFileModel
import Vulnology.Mod.FileInformationRuntime
import Vulnology.CWE.FileAccessModel

/-! Service configuration around the existing file interpreter, not a second
filesystem. Names are explicit interned entry names resolved to actual strings;
extensions are parsed from those names and looked up in a unique known catalog.
FTP uses raw file transport; Web selects raw, preprocessing or explicit denial.
Storage, service capability, actual delivery and processing remain distinct. -/
namespace CWE.ServedFileRuntime

inductive Host where | ftp | web deriving DecidableEq, BEq
inductive Extension where | absent | suffix (value : String) deriving DecidableEq, BEq
inductive Handler where | raw | preprocess deriving DecidableEq
inductive Binding where | specific (handler : Handler) | unhandled deriving DecidableEq
inductive Default where | raw | deny deriving DecidableEq
inductive Delivery where | raw | processed | denied deriving DecidableEq
structure Policy where
  files : FileInformationRuntime.Policy
  roots : Host → Option (Option FileInformationRuntime.Path)
  names : List (Nat × String)
  catalog : Option (List (Extension × Binding))
  default : Option Default
  serviceCapabilities : List ((Host × Nat × FileInformationRuntime.Path × FileInformationRuntime.Access) × Bool)
inductive Failure where
  | file (reason : FileInformationRuntime.Failure)
  | unknownRoot (host : Host) | outsideRoot (host : Host)
  | unknownName | ambiguousName | invalidName | invalidExtension
  | unknownCatalog | unclassifiedExtension | ambiguousExtension | unknownDefault
  | defaultDenied | unsafeFtpStorage | unhandledWebStorage | inconsistentArtifact
  deriving DecidableEq
def fromFile (value : Except FileInformationRuntime.Failure Value) : Except Failure Value :=
  value.mapError Failure.file
def filename (policy : Policy) (name : Nat) : Except Failure String := do
  let value ← CheckedInput.lookupUnique .unknownName .ambiguousName name policy.names
  let code ← CheckedInput.lookupUnique .unknownName .ambiguousName value
    (policy.names.map fun entry => (entry.2,entry.1))
  if code != name then throw .ambiguousName
  if value.isEmpty || value.toList.any (fun c => c == '/' || c == '\\' || c == '\x00') then
    throw .invalidName
  pure value
/-- Last literal period, preserving case. Structural character traversal is
kernel-reducible and does not depend on UTF-8 substring cursor internals. -/
def extension (name : String) : Except Failure Extension :=
  let characters := name.toList
  if characters.isEmpty then .error .invalidName else
  let suffix := characters.foldl (fun suffix character =>
    if character == '.' then some [] else suffix.map (fun current => character :: current))
    (none : Option (List Char))
  match suffix with
  | none => .ok .absent
  | some [] => .error .invalidExtension
  | some characters => .ok (.suffix (String.mk characters.reverse))
def binding (policy : Policy) (extension : Extension) : Except Failure Binding := do
  let catalog ← CheckedInput.require .unknownCatalog policy.catalog
  CheckedInput.lookupUnique .unclassifiedExtension .ambiguousExtension extension catalog
structure Selection where
  extension : Extension
  binding : Binding
  delivery : Delivery
  deriving DecidableEq
def deliveryFor (policy : Policy) : Binding → Except Failure Delivery
  | .specific .raw => .ok .raw
  | .specific .preprocess => .ok .processed
  | .unhandled => do
      let configured ← CheckedInput.require .unknownDefault policy.default
      pure (match configured with | .raw => Delivery.raw | .deny => .denied)
def select (policy : Policy) (name : Nat) : Except Failure Selection := do
  let name ← filename policy name
  let extension ← extension name
  let binding ← binding policy extension
  let delivery ← deliveryFor policy binding
  pure ⟨extension,binding,delivery⟩
def effectiveHandler : Delivery → FileInformationRuntime.Handler
  | .raw => .raw | .processed | .denied => .protectSource
def rootBinding (policy : Policy) (host : Host) : Except Failure (Option FileInformationRuntime.Path) :=
  CheckedInput.require (.unknownRoot host) (policy.roots host)
/-- The existing structural containment routine receives one explicitly known
root. This parameter projection does not turn FTP into WebRootInformation. -/
def inside (policy : Policy) (host : Host) (store : FileInformationRuntime.Store)
    (target : FileInformationRuntime.Resolved) : Except Failure Bool := do
  let root ← rootBinding policy host
  fromFile (FileInformationRuntime.underRoot {policy.files with documentRoot := some root} store target)
def selectWeb (policy : Policy) (store : FileInformationRuntime.Store)
    (scope : FileInformationRuntime.Resolved) (name : Nat) : Except Failure (Bool × Option Selection) := do
  let under ← inside policy .web store scope
  if under then
    let selected ← select policy name
    pure (true,some selected)
  else pure (false,none)
def assembly (policy : Policy) (host : Host) (path : FileInformationRuntime.Path)
    (delivery : Delivery) : Except Failure FileInformationRuntime.Policy := do
  let capabilities := (policy.serviceCapabilities.filter fun entry => entry.1.1 == host).map
    fun entry => (entry.1.2,entry.2)
  pure {policy.files with
    capabilities := capabilities
    handlers := [(path,effectiveHandler delivery)]
    documentRoot := some none}

structure Resource where
  version : Nat
  snapshot : FileInformationRuntime.Store
  artifact : FileInformationRuntime.Artifact
  name : String
  extension : Extension
  deriving DecidableEq
structure Placement where
  resource : Resource
  ftp : Bool
  web : Bool
  ftpAccess : Option FileInformationRuntime.Availability
  selection : Option Selection
  deriving DecidableEq
inductive Event where
  | file (event : FileInformationRuntime.Event)
  | stored (placement : Placement)
  | served (host : Host) (resource : Resource) (delivery : Delivery)
  | failed (reason : Failure)
  deriving DecidableEq
structure State where
  files : FileInformationRuntime.State
  version : Nat
  trace : List Event
  deriving DecidableEq
def describe (policy : Policy) (version : Nat) (store : FileInformationRuntime.Store)
    (artifact : FileInformationRuntime.Artifact) : Except Failure Resource := do
  let actual ← fromFile (FileInformationRuntime.resolve policy.files store artifact.path)
  if FileInformationRuntime.artifact store actual != artifact then throw .inconsistentArtifact
  let name ← filename policy actual.node.name
  let extension ← extension name
  pure ⟨version,store,artifact,name,extension⟩
def inspect (policy : Policy) (actor version : Nat) (store : FileInformationRuntime.Store)
    (event : FileInformationRuntime.Event) : Except Failure (List Event) := do
  match event with
  | .placed artifact _ _ _ =>
      if artifact.body == .directory then return [.file event]
      let resource ← describe policy version store artifact
      let target ← fromFile (FileInformationRuntime.resolve policy.files store artifact.path)
      let ftp ← inside policy .ftp store target
      let (web,selection) ← selectWeb policy store target target.node.name
      match selection with
      | some selected => if selected.extension != resource.extension then throw .inconsistentArtifact
      | none => pure ()
      let ftpAccess ← if ftp then do
          let transport ← assembly policy .ftp target.canonical .raw
          let availability ← fromFile (FileInformationRuntime.assess transport actor store target)
          pure (some availability)
        else pure none
      pure [.file event,.stored ⟨resource,ftp,web,ftpAccess,selection⟩]
  | _ => pure [.file event]
def inspectAll (policy : Policy) (actor version : Nat) (store : FileInformationRuntime.Store)
    (events : List FileInformationRuntime.Event) : Except Failure (List Event) :=
  events.foldlM (fun effects event => do
    let next ← inspect policy actor version store event
    pure (effects ++ next)) []
def sensitiveDenied (policy : Policy) (actor information : Nat) : Bool :=
  FileInformationRuntime.knownSensitive policy.files information &&
    FileInformationRuntime.decision (actor,information) policy.files.informationAuthorization == some false
def unsafeFtp (policy : Policy) (actor : Nat) (placement : Placement) : Bool :=
  placement.ftp && decide (placement.ftpAccess = some .available) &&
    placement.resource.artifact.values.any (sensitiveDenied policy actor)
def unsafeWeb (placement : Placement) : Bool :=
  placement.web && match placement.selection with
    | some selected => decide (selected.binding = .unhandled)
    | none => false
def permitted (policy : Policy) (actor : Nat) : Event → Bool
  | .stored placement => !unsafeFtp policy actor placement && !unsafeWeb placement
  | .file _ | .served _ _ _ | .failed _ => true
def checkEvents (protect : Bool) (policy : Policy) (actor : Nat) : List Event → Except Failure Unit
  | [] => .ok ()
  | event :: rest =>
      match event with
      | .stored placement =>
          if protect && unsafeFtp policy actor placement then .error .unsafeFtpStorage
          else if protect && unsafeWeb placement then .error .unhandledWebStorage
          else checkEvents protect policy actor rest
      | _ => checkEvents protect policy actor rest

inductive Command where
  | write (path : FileInformationRuntime.Path) (body : FileInformationRuntime.Body)
  | create (directory : FileInformationRuntime.Path) (name id : Nat) (body : FileInformationRuntime.Body)
  | open (host : Host) (path : FileInformationRuntime.Path) (handle : Nat)
  | serve (host : Host) (handle budget : Nat)
  deriving DecidableEq
structure Prepared where
  policy : FileInformationRuntime.Policy
  command : FileInformationRuntime.Command
  serving : Option (Host × FileInformationRuntime.Resolved × Delivery)
def storageAssembly (policy : Policy) (path : FileInformationRuntime.Path)
    (selection : Option Selection) : Except Failure FileInformationRuntime.Policy := do
  let web ← rootBinding policy .web
  /- None is constructed only for a structurally non-Web target. Its filesystem
     byte access uses raw handling, independently of any Web default. -/
  let handler := match selection with
    | some selected => effectiveHandler selected.delivery
    | none => FileInformationRuntime.Handler.raw
  pure {policy.files with handlers := [(path,handler)],documentRoot := some web}
def serviceDelivery (policy : Policy) (host : Host) (name : Nat) : Except Failure Delivery :=
  match host with
  | .ftp => .ok .raw
  | .web => do
      let selected ← select policy name
      pure selected.delivery
def prepare (policy : Policy) (state : State) : Command → Except Failure Prepared
  | .write path body => do
      let target ← fromFile (FileInformationRuntime.resolve policy.files state.files.store path)
      let (_,selected) ← selectWeb policy state.files.store target target.node.name
      let files ← storageAssembly policy target.canonical selected
      pure ⟨files,.write path body,none⟩
  | .create directory name id body => do
      if body == .directory then throw (.file .notFile)
      let parent ← fromFile (FileInformationRuntime.resolve policy.files state.files.store directory)
      let (_,selected) ← selectWeb policy state.files.store parent name
      let files ← storageAssembly policy (parent.canonical ++ [name]) selected
      pure ⟨files,.create directory name id body,none⟩
  | .open host path number => do
      let target ← fromFile (FileInformationRuntime.resolve policy.files state.files.store path)
      if target.node.body == .directory then throw (.file .notFile)
      let under ← inside policy host state.files.store target
      if !under then throw (.outsideRoot host)
      let delivery ← serviceDelivery policy host target.node.name
      let files ← assembly policy host target.canonical delivery
      pure ⟨files,.open path number,none⟩
  | .serve host handle budget => do
      let target ← fromFile (FileInformationRuntime.held state.files handle)
      let under ← inside policy host state.files.store target
      if !under then throw (.outsideRoot host)
      let delivery ← serviceDelivery policy host target.node.name
      let operation ← match delivery with
        | .raw => pure (FileInformationRuntime.Command.read handle)
        | .processed => pure (FileInformationRuntime.Command.execute handle budget)
        | .denied => throw .defaultDenied
      let files ← assembly policy host target.canonical delivery
      pure ⟨files,operation,some (host,target,delivery)⟩
def perform (policy : Policy) (actor : Nat) (state : State)
    (command : Command) : Except Failure State := do
  let prepared ← prepare policy state command
  let next ← fromFile (FileInformationRuntime.step false prepared.policy actor state.files prepared.command)
  let effects ← inspectAll policy actor (state.version+1) next.store
    (next.trace.drop state.files.trace.length)
  let effects ← match prepared.serving with
    | none => pure effects
    | some (host,target,delivery) => do
        let resource ← describe policy (state.version+1) next.store (FileInformationRuntime.artifact next.store target)
        pure (effects ++ [.served host resource delivery])
  pure ⟨next,state.version+1,effects⟩
def step (protect : Bool) (policy : Policy) (actor : Nat) (state : State)
    (command : Command) : Except Failure State :=
  match perform policy actor state command with
  | .error reason => .error reason
  | .ok atomic =>
      match checkEvents protect policy actor atomic.trace with
      | .error reason => .error reason
      | .ok _ => .ok {atomic with trace := state.trace ++ atomic.trace}
inductive Outcome where | done | error (reason : Failure) deriving DecidableEq
structure Result where
  state : State
  outcome : Outcome
  deriving DecidableEq
def run (protect : Bool) (policy : Policy) (actor : Nat) : State → List Command → Result
  | state,[] => ⟨state,.done⟩
  | state,command :: rest =>
      match step protect policy actor state command with
      | .error reason => ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩
      | .ok next => run protect policy actor next rest
structure Request where
  occurrence : Nat
  store : Option FileInformationRuntime.Store
  policy : Option Policy
  actor : Option Nat
  commands : List Command
def initial (store : FileInformationRuntime.Store) : State := ⟨FileInformationRuntime.initial store,0,[]⟩
def initialFailure (store : FileInformationRuntime.Store) (reason : Failure) : Result :=
  ⟨{initial store with trace := [.failed reason]},.error reason⟩
def evaluate (protect : Bool) (request : Request) : Result :=
  match request.store,request.policy,request.actor with
  | none,_,_ => initialFailure [] (.file .unknownStore)
  | some store,none,_ => initialFailure store (.file .unknownPolicy)
  | some store,some _,none => initialFailure store (.file .unknownActor)
  | some store,some policy,some actor => run protect policy actor (initial store) request.commands
inductive SummaryEvent where
  | file (event : FileInformationRuntime.SummaryEvent)
  | stored (ftp web : Bool) (ftpAccess : Option FileInformationRuntime.Availability)
      (handling : Option (Binding × Delivery))
  | served (host : Host) (delivery : Delivery)
  | failed (reason : Failure)
  deriving DecidableEq
def summarizeEvent : Event → SummaryEvent
  | .file event => .file (FileInformationRuntime.summarizeEvent event)
  | .stored placement => .stored placement.ftp placement.web placement.ftpAccess
      (placement.selection.map fun selected => (selected.binding,selected.delivery))
  | .served host _ delivery => .served host delivery
  | .failed reason => .failed reason
structure Summary where
  outcome : Outcome
  events : List SummaryEvent
  deriving DecidableEq
def summarize (result : Result) : Summary := ⟨result.outcome,result.state.trace.map summarizeEvent⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Request → Result) (request : Request) (history : List Audit) : Result × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.ServedFileRuntime
