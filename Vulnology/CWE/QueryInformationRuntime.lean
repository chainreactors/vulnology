import Vulnology.CWE.QueryInformationModel
import Vulnology.Mod.InformationExposureRuntime

namespace CWE.QueryInformationRuntime
namespace Content
export InformationExposureRuntime (Expr Artifact Reading)
end Content
open Content

structure Document where
  tag : Nat
  public : Bool
  values : List (Nat × Nat)
  body : Expr
  metadata : Expr
  deriving DecidableEq
abbrev World := List (Nat × Document)
inductive Selection where | all | tag (value : Nat) | contains (value : Nat) deriving DecidableEq
inductive Statistic where | count | sum (expression : Expr) deriving DecidableEq
inductive Query where
  | direct (document : Nat) | metadata (document : Nat) | search (term : Nat)
  | statistics (statistic : Statistic) (selection : Selection)
  deriving DecidableEq
inductive Input where | build | query (query : Query) | infer | unsupported deriving DecidableEq
structure Target where
  document : Nat
  expression : Expr
  deriving DecidableEq
structure Environment where
  world : World
  sensitivity : Option (List (Nat × Bool))
  authorization : Option (List ((Nat × Nat) × Bool))
  originalAccess : Option (List ((Nat × Nat) × Bool))
  metadataAccess : Option (List ((Nat × Nat) × Bool))
  indexAccess : Option (List (Nat × Bool))
  queryAccess : Option (List ((Nat × Query) × Bool))
  candidates : Option (List World)
  target : Option Target
  deriving DecidableEq
structure Program where
  indexOriginalAcl : Bool
  metadataOriginalAcl : Bool
  publicStatistics : Bool
  deriving DecidableEq
abbrev safe : Program := ⟨true,true,true⟩
abbrev raw : Program := ⟨false,false,false⟩
structure Request where
  occurrence : Nat
  actor : Option Nat
  input : Option Input
  observation : Option Bool
  deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unknownActor | unknownObservation | unsupported
  | unknownDocument | ambiguousDocument | content (reason : InformationExposureRuntime.Failure)
  | unknownSensitivity | ambiguousSensitivity | unknownAuthorization | ambiguousAuthorization
  | unknownOriginalAccess | ambiguousOriginalAccess | unknownMetadataAccess | ambiguousMetadataAccess
  | unknownIndexAccess | ambiguousIndexAccess | unknownQueryAccess | ambiguousQueryAccess | queryDenied
  | indexUnavailable | indexMismatch | alreadyBuilt | unknownWriter | writerFull | reading (reason : InformationExposureRuntime.Failure)
  | unknownCandidates | emptyCandidates | duplicateCandidate | actualWorldMissing | backgroundMismatch
  | unknownTarget | nonscalarTarget | targetNotSensitive | noStatistics | invalidObservation
  deriving DecidableEq
structure Capture where
  id : Nat
  document : Document
  body : List Nat
  metadata : List Nat
  deriving DecidableEq
structure Answer where
  content : List Nat
  sources : List Nat
  access : Bool
  deriving DecidableEq
structure Event where
  id : Nat
  actor : Nat
  query : Query
  answer : Answer
  allowed : Bool
  deriving DecidableEq
structure Observation where
  event : Event
  content : List Nat
  complete : Bool
  deriving DecidableEq
structure Knowledge where
  actor : Nat
  history : List Observation
  prior : List (World × Nat)
  posterior : List (World × Nat)
  fact : Nat
  deriving DecidableEq
inductive Trace where
  | attempt (occurrence : Nat) (input : Option Input)
  | captured (capture : Capture)
  | indexed (document : Nat) (content : List Nat)
  | queried (event : Event)
  | written (event value : Nat)
  | observed (event : Nat) (reading : Reading) (complete : Bool)
  | inferred (knowledge : Knowledge)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  captures : List Capture
  index : List (Nat × List Nat)
  built : Bool
  events : List Event
  outputs : List (Nat × List Nat)
  readings : List (Nat × Reading)
  observations : List Observation
  knowledge : List Knowledge
  remainingCells : Option Nat
  pending : List Nat
  failure : Option Failure
  trace : List Trace
  deriving DecidableEq

def initial (credits : Option Nat) : Machine := ⟨[],[],false,[],[],[],[],[],credits,[],none,[]⟩
def fail (state : Machine) (reason : Failure) : Machine :=
  { state with
    failure := if state.failure.isNone then some reason else state.failure
    trace := state.trace ++ [.error reason] }
def decision [BEq Key] (missing ambiguous : Failure) (policy : Option (List (Key × Bool))) (key : Key) : Except Failure Bool := do
  let policy ← CheckedInput.require missing policy
  CheckedInput.lookupUnique missing ambiguous key policy
def original (environment : Environment) (actor document : Nat) : Except Failure Bool :=
  decision .unknownOriginalAccess .ambiguousOriginalAccess environment.originalAccess (actor,document)
def authorization (environment : Environment) (actor information : Nat) : Option Bool :=
  (decision .unknownAuthorization .ambiguousAuthorization environment.authorization (actor,information)).toOption
def sensitivity (environment : Environment) (information : Nat) : Option Bool :=
  (decision .unknownSensitivity .ambiguousSensitivity environment.sensitivity information).toOption

def capture (world : World) (key : Nat) : Except Failure Capture := do
  let document ← CheckedInput.lookupUnique .unknownDocument .ambiguousDocument key world
  let body ← (InformationExposureRuntime.construct document.values document.body).mapError Failure.content
  let metadata ← (InformationExposureRuntime.construct document.values document.metadata).mapError Failure.content
  pure ⟨key,document,body,metadata⟩
def captures (world : World) : Except Failure (List Capture) :=
  world.mapM fun entry => capture world entry.1

def build : World → World → Machine → Machine
  | [],_,state => { state with built := true }
  | entry :: rest,world,state => match capture world entry.1 with
    | .error reason => fail state reason
    | .ok item => build rest world { state with
        captures := state.captures ++ [item]
        index := state.index ++ [(item.id,item.body)]
        trace := state.trace ++ [.captured item,.indexed item.id item.body] }

def selected (selection : Selection) (item : Capture) : Bool := match selection with
  | .all => true | .tag value => item.document.tag == value | .contains value => item.body.contains value

def statistic (kind : Statistic) (items : List Capture) : Except Failure Nat := match kind with
  | .count => .ok items.length
  | .sum expression => do
      let values ← items.mapM fun item => do
        let content ← (InformationExposureRuntime.construct item.document.values expression).mapError Failure.content
        match content with
        | [value] => pure value
        | _ => throw .nonscalarTarget
      pure values.sum

/-- Real content transformation: metadata expressions and indexed body snippets
are constructed from original values; statistics aggregate selected actual rows. -/
def answer (program : Program) (environment : Environment) (actor : Nat) (query : Query) : Except Failure Answer := do
  let items ← captures environment.world
  match query with
  | .direct key =>
      let item ← CheckedInput.lookupUnique .unknownDocument .ambiguousDocument key (items.map fun item => (item.id,item))
      let access ← original environment actor key
      pure ⟨item.body ++ item.metadata,[key],access⟩
  | .metadata key =>
      let item ← CheckedInput.lookupUnique .unknownDocument .ambiguousDocument key (items.map fun item => (item.id,item))
      let direct ← original environment actor key
      let derived ← decision .unknownMetadataAccess .ambiguousMetadataAccess environment.metadataAccess (actor,key)
      pure ⟨item.metadata,[key],derived && (!program.metadataOriginalAcl || direct)⟩
  | .search term =>
      let access ← decision .unknownIndexAccess .ambiguousIndexAccess environment.indexAccess actor
      let selected ← items.filterM fun item => do
        if !item.body.contains term then return false
        let direct ← original environment actor item.id
        pure (!program.indexOriginalAcl || direct)
      pure ⟨selected.flatMap (fun item => item.body),selected.map (fun item => item.id),access⟩
  | .statistics kind selection =>
      let selected := items.filter (fun item => selected selection item && (!program.publicStatistics || item.document.public))
      let total ← statistic kind selected
      pure ⟨[total],selected.map (fun item => item.id),true⟩

def classify (environment : Environment) (actor : Nat) (content : List Nat) : Except Failure Unit := do
  for value in content do
    let _ ← decision .unknownSensitivity .ambiguousSensitivity environment.sensitivity value
    let _ ← decision .unknownAuthorization .ambiguousAuthorization environment.authorization (actor,value)

/-- Search reads the actual stored index. Its independently reconstructed host
reference is checked first; a source cannot forge or silently replace an index. -/
def actualAnswer (program : Program) (environment : Environment) (actor : Nat) (query : Query)
    (index : List (Nat × List Nat)) : Except Failure Answer := do
  match query with
  | .search term =>
      let items ← captures environment.world
      if index != items.map (fun item => (item.id,item.body)) then throw .indexMismatch
      let access ← decision .unknownIndexAccess .ambiguousIndexAccess environment.indexAccess actor
      let selected ← index.filterM fun entry => do
        if !entry.2.contains term then return false
        let direct ← original environment actor entry.1
        pure (!program.indexOriginalAcl || direct)
      pure ⟨selected.flatMap Prod.snd,selected.map Prod.fst,access⟩
  | _ => answer program environment actor query

def write (event : Event) : List Nat → Machine → Machine
  | pending,state => match pending with
    | [] => { state with pending := [] }
    | value :: rest => match state.remainingCells with
      | none => fail state .unknownWriter
      | some 0 => fail state .writerFull
      | some (credits+1) => write event rest { state with
          outputs := state.outputs.map (fun output => if output.1 == event.id then (output.1,output.2 ++ [value]) else output)
          remainingCells := some credits
          pending := rest
          trace := state.trace ++ [.written event.id value] }

def observe (requested : Bool) (event : Event) (state : Machine) : Machine :=
  let content := (state.outputs.find? (fun output => output.1 == event.id)).map Prod.snd
  match InformationExposureRuntime.read (InformationExposureRuntime.publish (some event.id) content)
      (if requested then some event.actor else none) (some event.answer.access) with
  | .error reason => fail state (.reading reason)
  | .ok reading =>
      let complete := state.pending.isEmpty
      let observations := match reading with
        | .obtained _ _ content => state.observations ++ [⟨event,content,complete⟩]
        | _ => state.observations
      { state with
        readings := state.readings ++ [(event.id,reading)]
        observations := observations
        trace := state.trace ++ [.observed event.id reading complete] }

def query (program : Program) (environment : Environment) (request : Request) (actor : Nat) (input : Query) (state : Machine) : Machine :=
  match (show Except Failure (Answer × Bool × Bool) from do
    if !state.built then throw .indexUnavailable
    let allowed ← decision .unknownQueryAccess .ambiguousQueryAccess environment.queryAccess (actor,input)
    if !allowed then throw .queryDenied
    let observation ← CheckedInput.require .unknownObservation request.observation
    let result ← actualAnswer program environment actor input state.index
    classify environment actor result.content
    pure (result,allowed,observation)) with
  | .error reason => fail state reason
  | .ok (result,allowed,requested) =>
      let event : Event := ⟨state.events.length,actor,input,result,allowed⟩
      let admitted := { state with
        events := state.events ++ [event]
        outputs := state.outputs ++ [(event.id,[])]
        pending := result.content
        trace := state.trace ++ [.queried event] }
      observe requested event (write event result.content admitted)

/-- Public background is computed from actual original structure and public
content. Private expressions/values do not become attacker background knowledge. -/
def background (world : World) : Except Failure (List (Nat × Nat × Bool × List Nat)) := do
  let items ← captures world
  pure (items.map fun item => (item.id,item.document.tag,item.document.public,
    if item.document.public then item.body ++ item.metadata else []))
def targetFact (target : Target) (world : World) : Except Failure Nat := do
  let document ← CheckedInput.lookupUnique .unknownDocument .ambiguousDocument target.document world
  let content ← (InformationExposureRuntime.construct document.values target.expression).mapError Failure.content
  match content with
  | [value] => pure value
  | _ => throw .nonscalarTarget

def statistical : Query → Bool
  | .statistics _ _ => true | _ => false

def statisticalHistory (actor : Nat) (history : List Observation) : List Observation :=
  history.filter (fun observed => observed.event.actor == actor && statistical observed.event.query)

def inferData (program : Program) (environment : Environment) (actor : Nat) (history : List Observation) : Except Failure Knowledge := do
  let worlds ← CheckedInput.require .unknownCandidates environment.candidates
  if worlds.isEmpty then throw .emptyCandidates
  if worlds.eraseDups.length != worlds.length then throw .duplicateCandidate
  if !(worlds.contains environment.world) then throw .actualWorldMissing
  let target ← CheckedInput.require .unknownTarget environment.target
  let fact ← targetFact target environment.world
  if (← decision .unknownSensitivity .ambiguousSensitivity environment.sensitivity fact) != true then throw .targetNotSensitive
  let actualBackground ← background environment.world
  let prior ← worlds.mapM fun world => do
    if (← background world) != actualBackground then throw .backgroundMismatch
    let value ← targetFact target world
    let _ ← decision .unknownSensitivity .ambiguousSensitivity environment.sensitivity value
    pure (world,value)
  let observations := statisticalHistory actor history
  if observations.isEmpty then throw .noStatistics
  for observed in observations do
    if !observed.complete || !observed.event.allowed then throw .invalidObservation
    let allowed ← decision .unknownQueryAccess .ambiguousQueryAccess environment.queryAccess (actor,observed.event.query)
    if !allowed then throw .queryDenied
    let actual ← answer program environment actor observed.event.query
    if actual != observed.event.answer || observed.content != actual.content || !actual.access then throw .invalidObservation
  let posterior ← prior.filterM fun candidate => do
    let matching ← observations.mapM fun observed => do
      let predicted ← answer program { environment with world := candidate.1 } actor observed.event.query
      pure (predicted.access && predicted.content == observed.content)
    pure matching.and
  pure ⟨actor,observations,prior,posterior,fact⟩

def evaluate (program : Program) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none =>
      let attempted := { state with trace := state.trace ++ [.attempt request.occurrence request.input] }
      match (show Except Failure (Environment × Nat × Input) from do
        let environment ← CheckedInput.require .unknownEnvironment available
        let actor ← CheckedInput.require .unknownActor request.actor
        let input ← CheckedInput.require .unknownInput request.input
        pure (environment,actor,input)) with
      | .error reason => fail attempted reason
      | .ok (environment,actor,input) => match input with
        | .build => if state.built then fail attempted .alreadyBuilt else build environment.world environment.world attempted
        | .query input => query program environment request actor input attempted
        | .infer => match inferData program environment actor state.observations with
          | .error reason => fail attempted reason
          | .ok knowledge => { attempted with knowledge := state.knowledge ++ [knowledge],trace := attempted.trace ++ [.inferred knowledge] }
        | .unsupported => fail attempted .unsupported
abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)
inductive ReadSummary where | notRequested | notPublished | denied | obtained (cells : Nat) deriving DecidableEq
inductive QueryKind where | direct | metadata | search | statistics deriving DecidableEq
def kind : Query → QueryKind
  | .direct _ => .direct | .metadata _ => .metadata | .search _ => .search | .statistics _ _ => .statistics
inductive SummaryEvent where
  | attempt | captured (body metadata : Nat) | indexed (cells : Nat)
  | queried (kind : QueryKind) (cells : Nat) | written
  | observed (reading : ReadSummary) (complete : Bool)
  | inferred (queries prior posterior : Nat) | error (reason : Failure)
  deriving DecidableEq
/-- Full ordered audit, excluding values, expressions, query terms, document and actor identities. -/
def redact : Trace → SummaryEvent
  | .attempt _ _ => .attempt
  | .captured item => .captured item.body.length item.metadata.length
  | .indexed _ content => .indexed content.length
  | .queried event => .queried (kind event.query) event.answer.content.length
  | .written _ _ => .written
  | .observed _ reading complete => .observed (match reading with
      | .notRequested => .notRequested | .notPublished => .notPublished | .denied => .denied
      | .obtained _ _ content => .obtained content.length) complete
  | .inferred knowledge => .inferred knowledge.history.length knowledge.prior.length knowledge.posterior.length
  | .error reason => .error reason
structure Summary where
  captures : Nat
  queries : Nat
  written : Nat
  pending : Nat
  inferences : Nat
  failure : Option Failure
  trace : List SummaryEvent
  deriving DecidableEq
def summary (state : Machine) : Summary :=
  ⟨state.captures.length,state.events.length,(state.outputs.flatMap Prod.snd).length,state.pending.length,
    state.knowledge.length,state.failure,state.trace.map redact⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Operation) (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

/-- Host revalidation binds source results to original worlds, real query answers
and the complete read history. Arbitrary source-supplied inference labels do not count. -/
def verifiedObservation (program : Program) (environment : Environment) (state : Machine) (observed : Observation) : Prop :=
  observed ∈ state.observations ∧ observed.event ∈ state.events ∧ Trace.queried observed.event ∈ state.trace ∧
  (observed.event.id,.obtained observed.event.id observed.event.actor observed.content) ∈ state.readings ∧
  Trace.observed observed.event.id (.obtained observed.event.id observed.event.actor observed.content) observed.complete ∈ state.trace ∧
  answer program environment observed.event.actor observed.event.query = .ok observed.event.answer ∧
  observed.content = observed.event.answer.content.take observed.content.length ∧
  (observed.event.id,observed.content) ∈ state.outputs ∧ observed.event.answer.access = true

def verifiedKnowledge (program : Program) (environment : Environment) (state : Machine) (knowledge : Knowledge) : Prop :=
  knowledge ∈ state.knowledge ∧ Trace.inferred knowledge ∈ state.trace ∧
  inferData program environment knowledge.actor knowledge.history = .ok knowledge ∧
  (statisticalHistory knowledge.actor state.observations).take knowledge.history.length = knowledge.history ∧
  ∀ observed ∈ knowledge.history, verifiedObservation program environment state observed
abbrev inferenceModel (program : Program) (environment : Environment) (state : Machine) : QueryInference Unit Knowledge Nat Nat where
  content := {
    inScope := fun _ => True
    produced := fun _ knowledge => verifiedKnowledge program environment state knowledge
    contains := fun knowledge information => knowledge.fact = information
    sensitive := fun information => sensitivity environment information = some true }
  observed := fun _ knowledge actor => knowledge.actor = actor
  legitimateStatistics := fun _ knowledge actor =>
    ∀ observed ∈ knowledge.history, observed.event.actor = actor ∧ statistical observed.event.query = true ∧
      decision Failure.unknownQueryAccess .ambiguousQueryAccess environment.queryAccess (actor,observed.event.query) = .ok true
  priorUncertain := fun knowledge information => ∃ candidate ∈ knowledge.prior, candidate.2 ≠ information
  posteriorKnows := fun knowledge information => knowledge.posterior ≠ [] ∧ ∀ candidate ∈ knowledge.posterior, candidate.2 = information

def originalProtected (environment : Environment) (document actor : Nat) : Prop :=
  original environment actor document = .ok false

def contentModel (program : Program) (environment : Environment) (state : Machine) : InformationContent Unit Observation Nat where
  inScope := fun _ => True
  produced := fun _ observed => verifiedObservation program environment state observed
  contains := fun observed information => information ∈ observed.content
  sensitive := fun information => sensitivity environment information = some true

/-- Same original derived information must occur in the actual metadata or
indexed body. A statistical answer is not automatically an original data item. -/
def derived (environment : Environment) (document : Nat) (observed : Observation) (information : Nat) : Prop :=
  ∃ item, capture environment.world document = .ok item ∧ document ∈ observed.event.answer.sources ∧
    ((observed.event.query = .metadata document ∧ information ∈ item.metadata) ∨
     (∃ term, observed.event.query = .search term ∧ information ∈ item.body))
abbrev metadataModel (program : Program) (environment : Environment) (state : Machine) : DerivedInformation Unit Nat Observation Nat Nat where
  content := contentModel program environment state
  derivedFrom := fun _ document observed information => derived environment document observed information
  originalProtected := originalProtected environment
  available := fun _ observed actor information => observed.event.actor = actor ∧ information ∈ observed.content
abbrev indexModel (program : Program) (environment : Environment) (state : Machine) : SensitiveSearchIndex Unit Nat Observation Nat Nat where
  derived := metadataModel program environment state
  indexed := fun _ document observed => ∃ item term,
    capture environment.world document = .ok item ∧ (document,item.body) ∈ state.index ∧
    Trace.indexed document item.body ∈ state.trace ∧ observed.event.query = .search term ∧ term ∈ item.body

theorem evaluate_failed (program available request state reason) (failed : state.failure = some reason) :
    evaluate program available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) :
    execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history = (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.QueryInformationRuntime
