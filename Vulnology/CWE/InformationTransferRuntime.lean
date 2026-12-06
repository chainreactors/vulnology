import Vulnology.CWE.InformationTransferModel
import Vulnology.Mod.InformationExposureRuntime

namespace CWE.InformationTransferRuntime
namespace Content
export InformationExposureRuntime (Expr Artifact Resource Reading)
end Content
open Content

inductive Key where | document | packet | retired | unknown deriving DecidableEq
inductive Format where | html | json | unknown deriving DecidableEq
inductive Reference where | latest | unknown deriving DecidableEq
inductive TargetKey where | archive | network | page | unknown deriving DecidableEq
inductive Audience where | guest | owner | unknown deriving DecidableEq
inductive Lifecycle where | active | released deriving DecidableEq
inductive Kind where | storage | transfer | sharing deriving DecidableEq
structure Source where
  values : List (Nat × Nat)
  body : Expr
  metadata : Expr
  lifecycle : Lifecycle
  deriving DecidableEq
structure Target where
  kind : Kind
  resource : Nat
  deriving DecidableEq
structure Receiver where
  actor : Nat
  target : Target
  deriving DecidableEq
structure Environment where
  sources : List (Key × Source)
  targets : List (TargetKey × Target)
  sensitivity : Option (List (Nat × Bool))
  developer : Option (List ((Receiver × Nat) × Bool))
  authorization : Option (List ((Nat × Nat) × Bool))
  access : Option (List ((Nat × Nat) × Bool))
inductive Cleanup where | all | body | none deriving DecidableEq
structure Program where
  html : Cleanup
  json : Cleanup
  enforceDeveloper : Bool
  deriving DecidableEq
abbrev safe : Program := ⟨.all,.all,true⟩
inductive Input where
  | prepare (key : Key) (format : Format)
  | share (reference : Reference) (target : TargetKey) (audience : Audience)
  | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  observation : Option Bool
  deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unknownSource | ambiguousSource | releasedResource | unknownFormat
  | original (reason : InformationExposureRuntime.Failure)
  | body (reason : InformationExposureRuntime.Failure)
  | metadata (reason : InformationExposureRuntime.Failure)
  | unknownPrepared | unknownTarget | ambiguousTarget | unknownActor
  | unknownDeveloperPolicy | unknownDeveloperDecision | ambiguousDeveloperDecision | developerDenied
  | unknownAuthorization | unknownAuthorizationDecision | ambiguousAuthorizationDecision
  | unknownAccess | unknownAccessDecision | ambiguousAccessDecision | unknownObservation
  | recipientUnavailable
  | unknownWriter | writerFull | observation (reason : InformationExposureRuntime.Failure) | unsupported
  deriving DecidableEq
structure Capture where
  id : Nat
  key : Key
  source : Source
  original : List Nat
  deriving DecidableEq
structure Snapshot where
  id : Nat
  capture : Nat
  format : Format
  artifact : Artifact
  deriving DecidableEq
structure Share where
  id : Nat
  snapshot : Snapshot
  targetKey : TargetKey
  receiver : Receiver
  developer : List (Nat × Bool)
  deriving DecidableEq
inductive Trace where
  | attempt (occurrence : Nat) (input : Option Input)
  | captured (capture : Capture)
  | prepared (snapshot : Snapshot)
  | shared (share : Share)
  | written (share value : Nat)
  | observed (share : Nat) (reading : Reading)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  captures : List Capture
  snapshots : List Snapshot
  shares : List Share
  outputs : List (Nat × List Nat)
  readings : List (Nat × Reading)
  remainingCells : Option Nat
  pending : List Nat
  failure : Option Failure
  trace : List Trace
  reportedClean : List (Nat × Bool)
  deriving DecidableEq

def initial (credits : Option Nat) : Machine := ⟨[],[],[],[],[],credits,[],none,[],[]⟩
def fail (state : Machine) (reason : Failure) : Machine :=
  { state with
    failure := if state.failure.isNone then some reason else state.failure
    trace := state.trace ++ [.error reason] }
def actor : Audience → Except Failure Nat
  | .guest => .ok 1 | .owner => .ok 2 | .unknown => .error .unknownActor
def cleanup (program : Program) : Format → Except Failure Cleanup
  | .html => .ok program.html | .json => .ok program.json | .unknown => .error .unknownFormat
def rawExpression (source : Source) : Expr := .append source.body source.metadata
def contentRequest (environment : Environment) (request : Request) (source : Source) : InformationExposureRuntime.Request where
  occurrence := request.occurrence
  values := some source.values
  sensitivity := environment.sensitivity
  authorization := none
  access := none
  observer := some none
  sink := some .message
  publication := none
  writerAvailable := none
  logHistory := []
def part (environment : Environment) (request : Request) (source : Source) (expression : Expr) (scrub : Bool) :
    Except InformationExposureRuntime.Failure Artifact := do
  let input := contentRequest environment request source
  let prepared ← InformationExposureRuntime.prepare ⟨expression,scrub⟩ input
  pure (InformationExposureRuntime.build scrub prepared input).artifact

/-- Capture the independently rendered original before cleansing. The shared
interpreter/classifier/scrubber constructs each actual output part. -/
def prepare (program : Program) (environment : Environment) (request : Request) (key : Key) (format : Format) (state : Machine) : Machine :=
  match (show Except Failure (Source × Cleanup × List Nat) from do
    let source ← CheckedInput.lookupUnique .unknownSource .ambiguousSource key environment.sources
    if source.lifecycle = .released then throw .releasedResource
    let selected ← cleanup program format
    let original ← (InformationExposureRuntime.construct source.values (rawExpression source)).mapError Failure.original
    pure (source,selected,original)) with
  | .error reason => fail state reason
  | .ok (source,selected,original) =>
      let capture : Capture := ⟨state.captures.length,key,source,original⟩
      let captured := { state with captures := state.captures ++ [capture],trace := state.trace ++ [.captured capture] }
      match (show Except Failure Artifact from do
        let body ← (part environment request source source.body (selected != .none)).mapError Failure.body
        let metadata ← (part environment request source source.metadata (selected == .all)).mapError Failure.metadata
        pure (.message (body.content ++ metadata.content))) with
      | .error reason => fail captured reason
      | .ok artifact =>
          let snapshot : Snapshot := ⟨captured.snapshots.length,capture.id,format,artifact⟩
          { captured with snapshots := captured.snapshots ++ [snapshot],trace := captured.trace ++ [.prepared snapshot] }

def write (share : Share) : List Nat → Machine → Machine
  | pending,state => match state.failure with
    | some _ => state
    | none => match pending with
      | [] => { state with pending := [] }
      | value :: rest => match state.remainingCells with
        | none => fail state .unknownWriter
        | some 0 => fail state .writerFull
        | some (credits+1) => write share rest { state with
            outputs := state.outputs.map (fun output => if output.1 == share.id then (output.1,output.2 ++ [value]) else output)
            remainingCells := some credits
            pending := rest
            trace := state.trace ++ [.written share.id value] }
def observe (read : Bool) (access : Bool) (share : Share) (state : Machine) : Machine :=
  let content := (state.outputs.find? (fun output => output.1 == share.id)).map Prod.snd
  let resource := InformationExposureRuntime.publish (some share.receiver.target.resource) content
  match InformationExposureRuntime.read resource (if read then some share.receiver.actor else none) (some access) with
  | .error reason => fail state (.observation reason)
  | .ok reading => { state with readings := state.readings ++ [(share.id,reading)],trace := state.trace ++ [.observed share.id reading] }

/-- Developer disclosure, stakeholder sensitivity, stakeholder actor permission
and actual target access are independent host records. Validate all decisions;
unknown and equal-valued duplicate records never synthesize permission. -/
def share (program : Program) (environment : Environment) (request : Request) (reference : Reference)
    (targetKey : TargetKey) (audience : Audience) (state : Machine) : Machine :=
  match (show Except Failure (Snapshot × Receiver × List (Nat × Bool) × Bool × Bool) from do
    let snapshot ← match reference with
      | .unknown => .error .unknownPrepared
      | .latest => CheckedInput.require .unknownPrepared state.snapshots.getLast?
    let target ← CheckedInput.lookupUnique .unknownTarget .ambiguousTarget targetKey environment.targets
    let who ← actor audience
    let receiver : Receiver := ⟨who,target⟩
    let developer ← CheckedInput.require .unknownDeveloperPolicy environment.developer
    let authorization ← CheckedInput.require .unknownAuthorization environment.authorization
    let accessPolicy ← CheckedInput.require .unknownAccess environment.access
    let read ← CheckedInput.require .unknownObservation request.observation
    let decisions ← snapshot.artifact.content.mapM fun information => do
      let allowed ← CheckedInput.lookupUnique .unknownDeveloperDecision .ambiguousDeveloperDecision (receiver,information) developer
      let _ ← CheckedInput.lookupUnique .unknownAuthorizationDecision .ambiguousAuthorizationDecision (who,information) authorization
      if program.enforceDeveloper && !allowed then throw .developerDenied
      pure (information,allowed)
    let access ← CheckedInput.lookupUnique .unknownAccessDecision .ambiguousAccessDecision (who,target.resource) accessPolicy
    if target.kind = .transfer && !access then throw .recipientUnavailable
    pure (snapshot,receiver,decisions,access,read)) with
  | .error reason => fail state reason
  | .ok (snapshot,receiver,decisions,access,read) =>
      let event : Share := ⟨state.shares.length,snapshot,targetKey,receiver,decisions⟩
      let admitted := { state with
        shares := state.shares ++ [event]
        outputs := state.outputs ++ [(event.id,[])]
        pending := snapshot.artifact.content
        trace := state.trace ++ [.shared event] }
      observe read access event (write event snapshot.artifact.content admitted)

def evaluate (program : Program) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none =>
      let attempted := { state with trace := state.trace ++ [.attempt request.occurrence request.input] }
      match (show Except Failure (Environment × Input) from do
        let environment ← CheckedInput.require .unknownEnvironment available
        let input ← CheckedInput.require .unknownInput request.input
        pure (environment,input)) with
      | .error reason => fail attempted reason
      | .ok (environment,input) => match input with
        | .prepare key format => prepare program environment request key format attempted
        | .share reference target audience => share program environment request reference target audience attempted
        | .unsupported => fail attempted .unsupported
abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)
inductive ReadSummary where
  | notRequested | notPublished | denied | obtained (cells : Nat)
  deriving DecidableEq
inductive SummaryEvent where
  | attempt
  | captured (cells : Nat)
  | prepared (cells : Nat)
  | shared (kind : Kind) (cells : Nat)
  | written
  | observed (reading : ReadSummary)
  | error (reason : Failure)
  deriving DecidableEq
/-- Keep every ordered event and error while omitting contents, expression ASTs,
source identities, actors and target/resource identifiers. -/
def redact : Trace → SummaryEvent
  | .attempt _ _ => .attempt
  | .captured capture => .captured capture.original.length
  | .prepared snapshot => .prepared snapshot.artifact.content.length
  | .shared event => .shared event.receiver.target.kind event.snapshot.artifact.content.length
  | .written _ _ => .written
  | .observed _ reading => .observed (match reading with
      | .notRequested => .notRequested
      | .notPublished => .notPublished
      | .denied => .denied
      | .obtained _ _ content => .obtained content.length)
  | .error reason => .error reason
structure Summary where
  captures : Nat
  snapshots : Nat
  shares : Nat
  delivered : Nat
  pending : Nat
  failure : Option Failure
  trace : List SummaryEvent
  deriving DecidableEq
def summary (state : Machine) : Summary :=
  ⟨state.captures.length,state.snapshots.length,state.shares.length,(state.outputs.flatMap Prod.snd).length,state.pending.length,state.failure,state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Operation) (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

def messages (state : Machine) : List Snapshot := state.snapshots
abbrev contentModel (environment : Environment) (state : Machine) : InformationContent Unit Snapshot Nat where
  inScope := fun _ => True
  produced := fun _ artifact => artifact ∈ state.snapshots ∧ Trace.prepared artifact ∈ state.trace
  contains := fun artifact information => information ∈ artifact.artifact.content
  sensitive := fun information => ∃ policy, environment.sensitivity = some policy ∧
    CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy = .ok true
def verifiedCapture (environment : Environment) (state : Machine) (capture : Capture) : Prop :=
  capture ∈ state.captures ∧ Trace.captured capture ∈ state.trace ∧
  CheckedInput.lookupUnique Failure.unknownSource .ambiguousSource capture.key environment.sources = .ok capture.source ∧
  InformationExposureRuntime.construct capture.source.values (rawExpression capture.source) = .ok capture.original
def verifiedShare (environment : Environment) (state : Machine) (event : Share) : Prop :=
  event ∈ state.shares ∧ Trace.shared event ∈ state.trace ∧
  event.snapshot ∈ state.snapshots ∧ Trace.prepared event.snapshot ∈ state.trace ∧
  CheckedInput.lookupUnique Failure.unknownTarget .ambiguousTarget event.targetKey environment.targets = .ok event.receiver.target
def accessAuthorization (environment : Environment) (receiver : Receiver) : Option Bool :=
  match environment.access with
  | none => none
  | some policy => (CheckedInput.lookupUnique Failure.unknownAccessDecision .ambiguousAccessDecision (receiver.actor,receiver.target.resource) policy).toOption
def available (environment : Environment) (state : Machine) (snapshot : Snapshot) (receiver : Receiver) (information : Nat) : Prop :=
  ∃ event content,
    verifiedShare environment state event ∧ event.snapshot = snapshot ∧ event.receiver = receiver ∧
    accessAuthorization environment receiver = some true ∧
    (event.id,content) ∈ state.outputs ∧ information ∈ content
def authorization (environment : Environment) (actor information : Nat) : Option Bool :=
  match environment.authorization with
  | none => none
  | some policy => (CheckedInput.lookupUnique Failure.unknownAuthorizationDecision .ambiguousAuthorizationDecision (actor,information) policy).toOption
def developerAuthorization (environment : Environment) (receiver : Receiver) (information : Nat) : Option Bool :=
  match environment.developer with
  | none => none
  | some policy => (CheckedInput.lookupUnique Failure.unknownDeveloperDecision .ambiguousDeveloperDecision (receiver,information) policy).toOption
abbrev removalModel (environment : Environment) (state : Machine) : InformationRemoval Unit Capture Snapshot Nat Target Receiver where
  content := contentModel environment state
  originalContains := fun _ capture information => verifiedCapture environment state capture ∧ information ∈ capture.original
  preparedFrom := fun _ capture snapshot => snapshot.capture = capture.id
  activeIntentionalSharing := fun _ capture target => capture.source.lifecycle = .active ∧
    ∃ event, verifiedShare environment state event ∧ event.snapshot.capture = capture.id ∧ event.receiver.target = target
  available := fun _ snapshot target receiver information => receiver.target = target ∧ available environment state snapshot receiver information
  authorization := fun receiver information => authorization environment receiver.actor information
abbrev policyModel (environment : Environment) (state : Machine) : PolicyInformationExposure Unit Snapshot Nat Receiver where
  content := contentModel environment state
  intendedFunctionality := fun _ snapshot receiver information => ∃ event,
    verifiedShare environment state event ∧ event.snapshot = snapshot ∧ event.receiver = receiver ∧
    (information,true) ∈ event.developer
  developerAuthorization := developerAuthorization environment
  available := fun _ => available environment state
abbrev exposureModel (environment : Environment) (state : Machine) : InformationExposure Unit Snapshot Nat Receiver where
  content := contentModel environment state
  obtainable := fun _ snapshot receiver information => ∃ event resource content,
    verifiedShare environment state event ∧ event.snapshot = snapshot ∧ event.receiver = receiver ∧
    (event.id,.obtained resource receiver.actor content) ∈ state.readings ∧ information ∈ content
  authorization := fun receiver information => authorization environment receiver.actor information

/-- A synchronous transfer first validates the route. Each successful cell write
is delivery to that recipient; this does not model asynchronous network buffers.
The sent artifact is the actual delivered prefix, never the prepared payload. -/
abbrev sentModel (environment : Environment) (state : Machine) : SentInformation Unit (Share × List Nat) Nat Receiver where
  content := {
    inScope := fun _ => True
    produced := fun _ artifact => verifiedShare environment state artifact.1 ∧
      artifact.1.receiver.target.kind = .transfer ∧ (artifact.1.id,artifact.2) ∈ state.outputs
    contains := fun artifact information => information ∈ artifact.2
    sensitive := (contentModel environment state).sensitive }
  transmitted := fun _ artifact receiver => artifact.1.receiver = receiver ∧ artifact.1.receiver.target.kind = .transfer
  authorization := fun receiver information => authorization environment receiver.actor information

theorem evaluate_failed (program available request state reason) (failed : state.failure = some reason) : evaluate program available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) : execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history = (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.InformationTransferRuntime
