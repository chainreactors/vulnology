import Vulnology.CWE.FileInformationRuntime

/-! An admission/observation layer over FileInformationRuntime.step. The
existing interpreter alone walks paths and mutates files, handles and raw
events. This layer checks independently approved container/index decisions,
attaches each observation to its actual command version and full store, and
commits a command only after all derived observations pass admission.
The fragment covers raw open/read/list and post-placement accessibility;
it is not an archive parser, cloud IAM client or host filesystem frontend. -/
namespace CWE.FileAccessRuntime

structure Policy where
  files : FileInformationRuntime.Policy
  listingIntent : List ((Nat × FileInformationRuntime.Path) × Bool)
  deriving DecidableEq
inductive Failure where
  | file (reason : FileInformationRuntime.Failure)
  | unknownListingIntent | ambiguousListingIntent
  | containerDenied | listingDenied | inconsistentArtifact | inconsistentActor
  deriving DecidableEq
def fromFile (value : Except FileInformationRuntime.Failure Value) : Except Failure Value :=
  value.mapError Failure.file

/-- A resource is an actual node at one command's store version. Contents,
directory membership and indexes cannot be borrowed from another version. -/
structure Resource where
  version : Nat
  snapshot : FileInformationRuntime.Store
  path : FileInformationRuntime.Path
  node : FileInformationRuntime.Node
  deriving DecidableEq
def children (directory : Resource) : List Resource :=
  (directory.snapshot.filter fun node => node.parent == some directory.node.id).map
    fun node => ⟨directory.version,directory.snapshot,directory.path ++ [node.name],node⟩
def directlyInside (directory resource : Resource) : Prop :=
  resource.version = directory.version ∧ resource.snapshot = directory.snapshot ∧
  resource.node ∈ directory.snapshot ∧ resource.node.parent = some directory.node.id ∧
  resource.path = directory.path ++ [resource.node.name]
inductive Event where
  | file (event : FileInformationRuntime.Event)
  | accessible (resource : Resource) (actor : Nat)
  | indexed (directory : Resource) (actor : Nat) (resources : List Resource)
  | failed (reason : Failure)
  deriving DecidableEq
structure State where
  files : FileInformationRuntime.State
  version : Nat
  trace : List Event
  deriving DecidableEq

def actualResource (policy : Policy) (version : Nat) (store : FileInformationRuntime.Store)
    (artifact : FileInformationRuntime.Artifact) : Except Failure Resource := do
  let target ← fromFile (FileInformationRuntime.resolve policy.files store artifact.path)
  if FileInformationRuntime.artifact store target != artifact then throw .inconsistentArtifact
  pure ⟨version,store,target.canonical,target.node⟩
def observe (policy : Policy) (actor version : Nat) (store : FileInformationRuntime.Store)
    (event : FileInformationRuntime.Event) : Except Failure (List Event) := do
  let effects ← match event with
    | .opened handle => do
        let target ← fromFile (FileInformationRuntime.resolve policy.files store handle.path)
        if target.node.id != handle.node then throw .inconsistentArtifact
        pure [Event.accessible ⟨version,store,target.canonical,target.node⟩ actor]
    | .read reader artifact => do
        if reader != actor then throw .inconsistentActor
        let resource ← actualResource policy version store artifact
        pure [Event.accessible resource actor]
    | .listed reader artifact => do
        if reader != actor then throw .inconsistentActor
        let directory ← actualResource policy version store artifact
        if directory.node.body != .directory then throw .inconsistentArtifact
        pure [Event.accessible directory actor, Event.indexed directory actor (children directory)]
    | .placed artifact _ .available _ => do
        let resource ← actualResource policy version store artifact
        pure [Event.accessible resource actor]
    | _ => pure []
  pure (.file event :: effects)
def observeAll (policy : Policy) (actor version : Nat) (store : FileInformationRuntime.Store)
    (events : List FileInformationRuntime.Event) : Except Failure (List Event) :=
  events.foldlM (fun effects event => do
    let next ← observe policy actor version store event
    pure (effects ++ next)) []

/-- Non-access events have no authorization requirement. Every access/index
lookup is unique and explicit; malformed or missing policy returns an error. -/
def approval (policy : Policy) : Event → Except Failure Bool
  | .accessible resource actor => fromFile (FileInformationRuntime.unique .unknownAuthorization .ambiguousAuthorization
      (actor,resource.path) policy.files.containerAuthorization)
  | .indexed directory actor _ => CheckedInput.lookupUnique
      .unknownListingIntent .ambiguousListingIntent (actor,directory.path) policy.listingIntent
  | _ => .ok true
def allowed (policy : Policy) (event : Event) : Bool :=
  (approval policy event).toOption == some true
def deniedReason : Event → Failure
  | .indexed _ _ _ => .listingDenied
  | _ => .containerDenied
def checkEvent (protect : Bool) (policy : Policy) (event : Event) : Except Failure Unit := do
  let approved ← approval policy event
  if protect && !approved then throw (deniedReason event)
def checkEvents (protect : Bool) (policy : Policy) : List Event → Except Failure Unit
  | [] => .ok ()
  | event :: rest => do
      checkEvent protect policy event
      checkEvents protect policy rest

def step (protect : Bool) (policy : Policy) (actor : Nat) (state : State)
    (command : FileInformationRuntime.Command) : Except Failure State := do
  let next ← fromFile (FileInformationRuntime.step false policy.files actor state.files command)
  let effects ← observeAll policy actor (state.version + 1) next.store
    (next.trace.drop state.files.trace.length)
  checkEvents protect policy effects
  pure ⟨next,state.version+1,state.trace ++ effects⟩
inductive Outcome where | done | error (reason : Failure) deriving DecidableEq
structure Result where
  state : State
  outcome : Outcome
  deriving DecidableEq
def run (protect : Bool) (policy : Policy) (actor : Nat) : State → List FileInformationRuntime.Command → Result
  | state, [] => ⟨state,.done⟩
  | state, command :: rest =>
      match step protect policy actor state command with
      | .error reason => ⟨{state with trace := state.trace ++ [.failed reason]},.error reason⟩
      | .ok next => run protect policy actor next rest
structure Request where
  occurrence : Nat
  store : Option FileInformationRuntime.Store
  policy : Option Policy
  actor : Option Nat
  commands : List FileInformationRuntime.Command
  deriving DecidableEq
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
  | file (event : FileInformationRuntime.SummaryEvent) | accessible | indexed | failed (reason : Failure)
  deriving DecidableEq
def summarizeEvent : Event → SummaryEvent
  | .file event => .file (FileInformationRuntime.summarizeEvent event)
  | .accessible _ _ => .accessible | .indexed _ _ _ => .indexed
  | .failed reason => .failed reason
structure Summary where
  outcome : Outcome
  events : List SummaryEvent
  deriving DecidableEq
def summarize (result : Result) : Summary :=
  ⟨result.outcome,result.state.trace.map summarizeEvent⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Request → Result) (request : Request) (history : List Audit) :
    Result × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.FileAccessRuntime
