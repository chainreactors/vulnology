import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput

/-! Closed direct-Lean fragment interpreter. Values are natural-number data
items, not byte strings or arbitrary source-language secrets. Content is built
by actual lookup, literal construction, numeric precision projection and concat.
Sensitivity/authorization/access are independent explicit, unique host records.
Unknown/ambiguous evidence is an error, not empty content or a negative policy.
Classification is by actual value, so literals cannot hide a known sensitive
value behind a public/taint label. Audit excludes values, expressions and actors. -/
namespace CWE.InformationExposureRuntime

abbrev Content := List Nat
inductive Expr where
  | literal (value : Nat) | field (key : Nat) | project (key divisor : Nat)
  | append (left right : Expr)
  deriving DecidableEq
inductive Origin where | product | environment deriving DecidableEq
inductive Sink where
  | message | error (origin : Origin) | log (file : Nat) | debug (enabled : Bool)
  deriving DecidableEq
structure Program where
  expression : Expr
  scrub : Bool
  deriving DecidableEq
structure Request where
  occurrence : Nat
  values : Option (List (Nat × Nat))
  sensitivity : Option (List (Nat × Bool))
  authorization : Option (List ((Nat × Nat) × Bool))
  access : Option (List ((Nat × Nat) × Bool))
  observer : Option (Option Nat)
  sink : Option Sink
  publication : Option Nat
  writerAvailable : Option Bool
  logHistory : List (Nat × Content)
  deriving DecidableEq
inductive Failure where
  | unknownValues | unknownInformation | ambiguousInformation | invalidProjection
  | unknownSensitivity | ambiguousSensitivity | unknownAuthorization | ambiguousAuthorization
  | unknownAccess | ambiguousAccess | unknownObservation | unknownSink | unknownWriter | logUnavailable
  deriving DecidableEq

abbrev require (failure : Failure) : Option α → Except Failure α :=
  CheckedInput.require failure

abbrev lookupUnique [BEq Key] (missing ambiguous : Failure) (key : Key) (entries : List (Key × Value)) : Except Failure Value :=
  CheckedInput.lookupUnique missing ambiguous key entries

def construct (values : List (Nat × Nat)) : Expr → Except Failure Content
  | .literal value => .ok [value]
  | .field key => do
      let value ← lookupUnique .unknownInformation .ambiguousInformation key values
      pure [value]
  | .project key divisor => do
      if divisor = 0 then throw .invalidProjection
      let value ← lookupUnique .unknownInformation .ambiguousInformation key values
      pure [value / divisor]
  | .append left right => do
      let l ← construct values left
      let r ← construct values right
      pure (l ++ r)

structure Prepared where
  classified : List (Nat × Bool)
  actor : Option Nat
  authorizations : List ((Nat × Nat) × Bool)
  access : Option Bool
  sink : Sink
  deriving DecidableEq

def filterContent (scrub : Bool) (classified : List (Nat × Bool)) : Content :=
  let values := classified.map Prod.fst
  if scrub then values.filter (fun information => !decide ((information, true) ∈ classified)) else values

def prepare (program : Program) (request : Request) : Except Failure Prepared := do
  let values ← require .unknownValues request.values
  let policy ← require .unknownSensitivity request.sensitivity
  let actor ← require .unknownObservation request.observer
  let sink ← require .unknownSink request.sink
  let content ← construct values program.expression
  let classified ← content.mapM fun information => do
    let sensitive ← lookupUnique .unknownSensitivity .ambiguousSensitivity information policy
    pure (information, sensitive)
  let output := filterContent program.scrub classified
  let authorizations ← match actor with
    | none => pure []
    | some actor => do
        let policy ← require .unknownAuthorization request.authorization
        output.mapM fun information => do
          let allowed ← lookupUnique .unknownAuthorization .ambiguousAuthorization (actor, information) policy
          pure ((actor, information), allowed)
  let access ← match actor, request.publication with
    | some actor, some resource => do
        let policy ← require .unknownAccess request.access
        let allowed ← lookupUnique .unknownAccess .ambiguousAccess (actor, resource) policy
        pure (some allowed)
    | _, _ => pure none
  match sink with
  | .log _ =>
      let available ← require .unknownWriter request.writerAvailable
      if !available then throw .logUnavailable
  | _ => pure ()
  pure ⟨classified, actor, authorizations, access, sink⟩

inductive DebugInstruction where | emit (content : Content) deriving DecidableEq

def runDebug (code : List DebugInstruction) : Content :=
  code.flatMap (fun instruction => match instruction with | .emit content => content)

inductive Artifact where
  | message (content : Content) | error (origin : Origin) (content : Content)
  | log (file : Nat) (content : Content) | debug (code : List DebugInstruction)
  deriving DecidableEq

def Artifact.content : Artifact → Content
  | .message content | .error _ content | .log _ content => content
  | .debug code => runDebug code

structure Resource where
  id : Nat
  content : Content
  deriving DecidableEq
inductive Reading where
  | notRequested | notPublished | denied | obtained (resource actor : Nat) (content : Content)
  deriving DecidableEq

/-- A read returns the actual published content. Unknown access is rejected. -/
def read (resource : Option Resource) (actor : Option Nat) (access : Option Bool) : Except Failure Reading :=
  match actor, resource with
  | none, _ => .ok .notRequested
  | some _, none => .ok .notPublished
  | some actor, some resource =>
      match access with
      | none => .error .unknownAccess
      | some false => .ok .denied
      | some true => .ok (.obtained resource.id actor resource.content)

structure Effects where
  artifact : Artifact
  logs : List (Nat × Content)
  debugCode : List DebugInstruction
  published : Option Resource
  reading : Reading
  deriving DecidableEq

/-- Constructing debug code and executing it are separate operations. Logs
append real content; ordinary/error messages never implicitly write a log. -/
structure Emission where
  artifact : Artifact
  logs : List (Nat × Content)
  debugCode : List DebugInstruction
  deliverable : Option Content
  deriving DecidableEq

def build (scrub : Bool) (prepared : Prepared) (request : Request) : Emission :=
  let content := filterContent scrub prepared.classified
  match prepared.sink with
  | .message => ⟨Artifact.message content, request.logHistory, [], some content⟩
  | .error origin => ⟨Artifact.error origin content, request.logHistory, [], some content⟩
  | .log file => ⟨.log file content, request.logHistory ++ [(file, content)], [], some content⟩
  | .debug enabled =>
      let code := [DebugInstruction.emit content]
      ⟨.debug code, request.logHistory, code, if enabled then some (runDebug code) else none⟩

def publish (resource : Option Nat) (content : Option Content) : Option Resource :=
  match resource, content with
  | some resource, some content => some ⟨resource, content⟩
  | _, _ => none

def emit (scrub : Bool) (prepared : Prepared) (request : Request) : Except Failure Effects := do
  let built := build scrub prepared request
  let published := publish request.publication built.deliverable
  let reading ← read published prepared.actor prepared.access
  pure ⟨built.artifact, built.logs, built.debugCode, published, reading⟩

inductive Evaluation where
  | done (prepared : Prepared) (effects : Effects) | error (reason : Failure)
  deriving DecidableEq

def evaluate (program : Program) (request : Request) : Evaluation :=
  match prepare program request with
  | .error reason => .error reason
  | .ok prepared => match emit program.scrub prepared request with
    | .error reason => .error reason
    | .ok effects => .done prepared effects

/-- Every model is bound to one successful complete execution. Analysis errors
have no successful event model and cannot be interpreted as absent secrets. -/
def contentModel (program : Program) (request : Request) (prepared : Prepared) (effects : Effects)
    (_actual : evaluate program request = .done prepared effects) : InformationContent Unit Artifact Nat where
  inScope := fun _ => True
  produced := fun _ artifact => artifact = effects.artifact
  contains := fun artifact information => information ∈ artifact.content
  sensitive := fun information => (information, true) ∈ prepared.classified

def insertionModel (program : Program) (request : Request) (prepared : Prepared) (effects : Effects)
    (actual : evaluate program request = .done prepared effects) : InformationInsertion Unit Artifact Nat where
  content := contentModel program request prepared effects actual
  generatedError := fun _ artifact => ∃ origin content, artifact = .error origin content
  writtenLog := fun _ artifact => ∃ file content, artifact = .log file content
  insertedDebugCode := fun _ artifact => ∃ code, artifact = .debug code

def exposureModel (program : Program) (request : Request) (prepared : Prepared) (effects : Effects)
    (actual : evaluate program request = .done prepared effects) : InformationExposure Unit Artifact Nat Nat where
  content := contentModel program request prepared effects actual
  obtainable := fun _ artifact actor information =>
    ∃ resource content, effects.reading = .obtained resource actor content ∧
      content = artifact.content ∧ information ∈ content
  authorization := fun actor information =>
    (prepared.authorizations.find? (fun entry => entry.1 == (actor, information))).map Prod.snd

inductive Destination where | message | error (origin : Origin) | log (file : Nat) | debug deriving DecidableEq
inductive Summary where
  | done (destination : Destination) (items : Nat) (published obtained : Bool)
  | error (reason : Failure)
  deriving DecidableEq

def destination : Artifact → Destination
  | .message _ => .message | .error origin _ => .error origin | .log file _ => .log file | .debug _ => .debug

def summarize : Evaluation → Summary
  | .error reason => .error reason
  | .done _ effects => .done (destination effects.artifact) effects.artifact.content.length
      effects.published.isSome (match effects.reading with | .obtained _ _ _ => true | _ => false)
abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.InformationExposureRuntime
