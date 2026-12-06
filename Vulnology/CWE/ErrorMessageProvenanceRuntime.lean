import Vulnology.CWE.ErrorMessageProvenanceModel
import Vulnology.Mod.InformationExposureRuntime

namespace CWE.ErrorMessageProvenanceRuntime
namespace Content
export InformationExposureRuntime (Expr Origin Artifact Prepared Emission Reading Resource)
end Content
open Content

inductive FileKey where | present | missing | unknown deriving DecidableEq
inductive EngineKey where | runtime | unknown deriving DecidableEq
inductive Argument where | zero | one | two deriving DecidableEq
def Argument.value : Argument → Nat | .zero => 0 | .one => 1 | .two => 2
structure File where
  path : Nat
  present : Bool
  deriving DecidableEq
structure Engine where
  location : Nat
  diagnostic : Expr
  scrub : Bool
  deriving DecidableEq
structure Environment where
  files : List (FileKey × File)
  engines : List (EngineKey × Engine)
  sensitivity : Option (List (Nat × Bool))
  authorization : Option (List ((Nat × Nat) × Bool))
  access : Option (List ((Nat × Nat) × Bool))
inductive Handler where | propagate | wrap | catch deriving DecidableEq
structure Program where
  localDetailed : Bool
  localScrub : Bool
  handler : Handler
  wrapperScrub : Bool
  deriving DecidableEq
abbrev safe : Program := ⟨true,true,.catch,true⟩
inductive Input where
  | open (key : FileKey)
  | divide (engine : EngineKey) (numerator denominator : Argument)
  | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  observer : Option (Option Nat)
  publication : Option Nat
  deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unknownFile | ambiguousFile | unknownOrigin | ambiguousOrigin
  | content (reason : InformationExposureRuntime.Failure)
  | unknownWriter | writerFull | observation (reason : InformationExposureRuntime.Failure) | unsupported
  deriving DecidableEq
inductive Result where | value (value : Nat) | missingFile (path : Nat) | divisionByZero deriving DecidableEq
inductive Event where
  | file (id : Nat) (key : FileKey) (file : File) (result : Result)
  | call (id : Nat) (key : EngineKey) (engine : Engine) (numerator denominator : Nat) (result : Result)
  deriving DecidableEq
def Event.id : Event → Nat | .file id _ _ _ | .call id _ _ _ _ _ => id
def Event.failed : Event → Prop
  | .file _ _ item result => item.present = false ∧ result = .missingFile item.path
  | .call _ _ _ _ denominator result => denominator = 0 ∧ result = .divisionByZero
inductive Factory where
  | checked (event : Nat)
  | external (event : Nat)
  | wrapper (event parent : Nat)
  | caught (event : Nat)
  deriving DecidableEq
structure Message where
  id : Nat
  artifact : Artifact
  deriving DecidableEq
inductive Trace where
  | performed (event : Event)
  | identified (event : Nat)
  | generated (factory : Factory) (message : Message)
  | written (message value : Nat)
  | observed (message : Nat) (reading : Reading)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  events : List Event
  conditions : List Nat
  productions : List (Factory × Message)
  outputs : List (Nat × List Nat)
  readings : List (Nat × Reading)
  remainingCells : Option Nat
  pending : List Nat
  failure : Option Failure
  trace : List Trace
  reportedOrigins : List (Nat × Option Origin)
  deriving DecidableEq

def initial (credits : Option Nat) : Machine := ⟨[],[],[],[],[],credits,[],none,[],[]⟩
def fail (state : Machine) (reason : Failure) : Machine :=
  { state with failure := if state.failure.isNone then some reason else state.failure,trace := state.trace ++ [.error reason] }
def identify (event : Event) (state : Machine) : Machine :=
  { state with conditions := state.conditions ++ [event.id],trace := state.trace ++ [.identified event.id] }
def admit (event : Event) (state : Machine) : Machine :=
  { state with events := state.events ++ [event],trace := state.trace ++ [.performed event] }
def call (numerator denominator : Nat) : Result := if denominator = 0 then .divisionByZero else .value (numerator / denominator)
def openFile (file : File) : Result := if file.present then .value 1 else .missingFile file.path

def contentRequest (environment : Environment) (request : Request) (origin : Origin) (values : List (Nat × Nat)) : InformationExposureRuntime.Request where
  occurrence := request.occurrence
  values := some values
  sensitivity := environment.sensitivity
  authorization := environment.authorization
  access := environment.access
  observer := request.observer
  sink := some (.error origin)
  publication := request.publication
  writerAvailable := none
  logHistory := []

def write (message : Message) : List Nat → Machine → Machine
  | pending,state => match state.failure with
    | some _ => state
    | none => match pending with
      | [] => { state with pending := [] }
      | value :: rest => match state.remainingCells with
        | none => fail state .unknownWriter
        | some 0 => fail state .writerFull
        | some (credits+1) => write message rest { state with
            outputs := state.outputs.map (fun output => if output.1 == message.id then (output.1,output.2 ++ [value]) else output)
            remainingCells := some credits
            pending := rest
            trace := state.trace ++ [.written message.id value] }

/-- Observe only the actual persisted output prefix using the existing shared
publish/read implementation. This read-only boundary can observe a prefix after
writer failure; a second error is traced without replacing the first failure. -/
def observe (request : Request) (prepared : Prepared) (message : Message) (state : Machine) : Machine :=
  let actual := state.outputs.find? (fun output => output.1 == message.id)
  let resource := InformationExposureRuntime.publish request.publication (actual.map Prod.snd)
  match InformationExposureRuntime.read resource prepared.actor prepared.access with
  | .error reason => fail state (.observation reason)
  | .ok reading => { state with readings := state.readings ++ [(message.id,reading)],trace := state.trace ++ [.observed message.id reading] }

/-- Reuse the existing expression evaluator, unique sensitivity/access admission,
scrubber and artifact builder. It does not publish/read a complete payload before
the cell writer. Actual factories append generation evidence before delivery. -/
def generate (factory : Factory) (origin : Origin) (expression : Expr) (scrub : Bool)
    (values : List (Nat × Nat)) (environment : Environment) (request : Request) (state : Machine) : Machine :=
  let program : InformationExposureRuntime.Program := ⟨expression,scrub⟩
  let input := contentRequest environment request origin values
  match InformationExposureRuntime.prepare program input with
  | .error reason => fail state (.content reason)
  | .ok prepared =>
      let emission := InformationExposureRuntime.build scrub prepared input
      let message : Message := ⟨state.productions.length,emission.artifact⟩
      let generated := { state with
        productions := state.productions ++ [(factory,message)]
        outputs := state.outputs ++ [(message.id,[])]
        pending := message.artifact.content
        trace := state.trace ++ [.generated factory message] }
      observe request prepared message (write message message.artifact.content generated)

def localExpression (detailed : Bool) : Expr := if detailed then .append (.literal 10) (.field 0) else .literal 10
def wrapperExpression (content : List Nat) : Expr := content.foldr (fun value rest => .append (.literal value) rest) (.literal 30)
def formatLocal (program : Program) (environment : Environment) (request : Request) (event : Event) (path : Nat) (state : Machine) : Machine :=
  generate (.checked event.id) .product (localExpression program.localDetailed) program.localScrub [(0,path)] environment request (identify event state)
def external (environment : Environment) (request : Request) (event : Event) (engine : Engine) (state : Machine) : Machine :=
  generate (.external event.id) .environment engine.diagnostic engine.scrub [(0,engine.location)] environment request state

def handle (program : Program) (environment : Environment) (request : Request) (event : Event) (engine : Engine) (state : Machine) : Machine :=
  match program.handler with
  | .catch => generate (.caught event.id) .product (.literal 20) true [] environment request (identify event state)
  | .propagate => external environment request event engine state
  | .wrap =>
      let emitted := external environment request event engine state
      match emitted.failure with
      | some _ => emitted
      | none => match emitted.productions.getLast? with
        | none => fail emitted .unknownOrigin
        | some (_,parent) => generate (.wrapper event.id parent.id) .product
            (wrapperExpression parent.artifact.content) program.wrapperScrub [] environment request (identify event emitted)

def evaluate (program : Program) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none => match (show Except Failure Machine from do
      let environment ← CheckedInput.require .unknownEnvironment available
      let input ← CheckedInput.require .unknownInput request.input
      let id := state.events.length
      match input with
      | .unsupported => .error .unsupported
      | .open key =>
          let file ← CheckedInput.lookupUnique .unknownFile .ambiguousFile key environment.files
          let result := openFile file
          let event := Event.file id key file result
          let active := admit event state
          match result with
          | .value _ => pure active
          | .missingFile path => pure (formatLocal program environment request event path active)
          | .divisionByZero => .error .unsupported
      | .divide key numerator denominator =>
          let engine ← CheckedInput.lookupUnique .unknownOrigin .ambiguousOrigin key environment.engines
          let result := call numerator.value denominator.value
          let event := Event.call id key engine numerator.value denominator.value result
          let active := admit event state
          match result with
          | .value _ => pure active
          | .divisionByZero => pure (handle program environment request event engine active)
          | .missingFile _ => .error .unsupported) with
    | .ok result => result
    | .error reason => fail state reason

abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)
structure Summary where
  events : Nat
  messages : Nat
  delivered : Nat
  pending : Nat
  failure : Option Failure
  deriving DecidableEq
def summary (state : Machine) : Summary := ⟨state.events.length,state.productions.length,(state.outputs.flatMap Prod.snd).length,state.pending.length,state.failure⟩
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Operation) (available : Option Environment) (request : Request) (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

def messages (state : Machine) : List Message := state.productions.map Prod.snd
abbrev contentModel (environment : Environment) (state : Machine) : InformationContent Unit Message Nat where
  inScope := fun _ => True
  produced := fun _ message => message ∈ messages state
  contains := fun message information => information ∈ message.artifact.content
  sensitive := fun information => ∃ policy, environment.sensitivity = some policy ∧
    CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy = .ok true
abbrev insertionModel (environment : Environment) (state : Machine) : InformationInsertion Unit Message Nat where
  content := contentModel environment state
  generatedError := fun _ message => ∃ origin content, message.artifact = .error origin content
  writtenLog := fun _ _ => False
  insertedDebugCode := fun _ _ => False

def verifiedEvent (environment : Environment) (event : Event) : Prop := match event with
  | .file _ key file result => CheckedInput.lookupUnique Failure.unknownFile .ambiguousFile key environment.files = .ok file ∧ result = openFile file
  | .call _ key engine numerator denominator result =>
      CheckedInput.lookupUnique Failure.unknownOrigin .ambiguousOrigin key environment.engines = .ok engine ∧ result = call numerator denominator

def generatedBy (state : Machine) (factory : Factory) (message : Message) : Prop :=
  (factory,message) ∈ state.productions ∧ Trace.generated factory message ∈ state.trace

def productFactory (state : Machine) (event : Event) (message : Message) : Prop :=
  generatedBy state (.checked event.id) message ∨ generatedBy state (.caught event.id) message ∨
    ∃ parent, generatedBy state (.wrapper event.id parent.id) message ∧
      generatedBy state (.external event.id) parent
abbrev provenanceModel (environment : Environment) (state : Machine) : ErrorMessageProvenance Unit Message Nat Event Nat where
  insertion := insertionModel environment state
  identifiesError := fun _ event condition => event ∈ state.events ∧ verifiedEvent environment event ∧
    event.failed ∧ condition = event.id ∧ condition ∈ state.conditions ∧ Trace.identified condition ∈ state.trace
  createsOwnMessage := fun _ event condition message => condition = event.id ∧ productFactory state event message
  performs := fun _ event => event ∈ state.events ∧ verifiedEvent environment event
  externallyGenerates := fun _ event message =>
    (∃ id key engine numerator denominator, event = .call id key engine numerator denominator .divisionByZero ∧ denominator = 0) ∧
    generatedBy state (.external event.id) message
  notDirectlyGeneratedOrControlled := fun _ event message =>
    ∃ id key engine numerator, event = .call id key engine numerator 0 .divisionByZero ∧
      generatedBy state (.external id) message

/-- Observation reuses the existing content/exposure vocabulary and shared read.
Only actual prefix cells obtained for this message can establish exposure. -/
abbrev exposureModel (environment : Environment) (state : Machine) : InformationExposure Unit Message Nat Nat where
  content := contentModel environment state
  obtainable := fun _ message actor information => ∃ resource content,
    (message.id,.obtained resource actor content) ∈ state.readings ∧ information ∈ content
  authorization := fun actor information => match environment.authorization with
    | none => none
    | some policy => match CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownAuthorization .ambiguousAuthorization (actor,information) policy with
      | .error _ => none
      | .ok allowed => some allowed

theorem evaluate_failed (program available request state reason) (failed : state.failure = some reason) : evaluate program available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) : execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history = (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.ErrorMessageProvenanceRuntime
