import Vulnology.CWE.SecurityRecordingModel
import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ControlAuditRuntime

/-! Finite direct-Lean security-recording protocol. Real credential comparison,
preview decisions and heartbeat operations produce immutable event occurrences.
Canonical bindings, relevance, required details, sensitivity and processing
capacity belong to the host. Actual log payloads and display cells are appended;
reported counts never establish a record. A write failure preserves its prefix. -/
namespace CWE.SecurityRecordingRuntime

inductive Actor where | alice | bob deriving DecidableEq
inductive Entity where | account | document deriving DecidableEq
inductive Name where | account | accountAlias | document | documentAlias deriving DecidableEq
inductive Credential where | first | second deriving DecidableEq
inductive Kind where | authenticated | authenticationFailed | preview | heartbeat deriving DecidableEq
inductive Field where | subject | source | verdict deriving DecidableEq
inductive Token where
  | event (key : Nat) | subject (name : Name) | source (actor : Actor)
  | verdict (allowed : Bool) | credential (value : Credential)
  deriving DecidableEq
structure Binding where
  canonical : Name
  alternatives : List Name
  deriving DecidableEq
structure Environment where
  directory : Entity → Option Binding
  expectedCredential : Actor → Credential
  safeAction : Entity → Bool
  importantFields : Kind → List Field
  delivery : Kind → SecurityInformationDelivery
  requiredDetails : Kind → List Field
  securityCritical : Kind → Bool
  canonicalRequired : Kind → Bool
  processingCapacity : Nat
  sensitive : Token → Bool
inductive Input where
  | authenticate (actor : Actor) (entity : Entity) (name : Name) (credential : Credential)
  | preview (actor : Actor) (entity : Entity) (name : Name)
  | heartbeat (actor : Actor)
  | unsupported
  deriving DecidableEq
structure Request where
  occurrence : Nat
  input : Option Input
  deriving DecidableEq
inductive Failure where
  | unknownEnvironment | unknownInput | unknownCanonical | unboundName
  | missingSubject | missingVerdict | unsupportedInput | unknownWriter | writerFull
  deriving DecidableEq
structure Actual where
  key : Nat
  kind : Kind
  actor : Actor
  entity : Option Entity
  supplied : Option Name
  canonical : Option Name
  verdict : Option Bool
  credential : Option Credential
  deriving DecidableEq
structure Entry where
  key : Nat
  tokens : List Token
  deriving DecidableEq
inductive Trace where
  | occurred (key : Nat) (kind : Kind)
  | displayed (tokens : List Token)
  | written (entry : Entry)
  | error (reason : Failure)
  deriving DecidableEq
structure Machine where
  events : List Actual
  logs : List Entry
  display : List Entry
  successfulWork : Nat
  processedRequests : Nat
  remainingWrites : Option Nat
  pending : List Entry
  failure : Option Failure
  trace : List Trace
  reportedWrites : Nat
  deriving DecidableEq

def initial (credits : Option Nat) : Machine := ⟨[],[],[],0,0,credits,[],none,[],0⟩
inductive Names where | canonical | supplied | both deriving DecidableEq
inductive Destination where | log | display | both | suppress deriving DecidableEq
inductive Channel where | approved | log | display | both | suppress deriving DecidableEq
inductive Copies where | once | triple deriving DecidableEq
structure Program where
  names : Names
  source : Bool
  channel : Channel
  copies : Copies
  secret : Bool
  split : Bool
  deriving DecidableEq
abbrev faithful : Program := ⟨.canonical,true,.approved,.once,false,false⟩

def resolve (environment : Environment) (entity : Entity) (name : Name) : Except Failure Binding :=
  match environment.directory entity with
  | none => .error .unknownCanonical
  | some binding =>
      if name == binding.canonical || binding.alternatives.contains name then .ok binding else .error .unboundName

def field (actual : Actual) : Field → Except Failure Token
  | .subject => match actual.canonical with | none => .error .missingSubject | some name => .ok (.subject name)
  | .source => .ok (.source actual.actor)
  | .verdict => match actual.verdict with | none => .error .missingVerdict | some verdict => .ok (.verdict verdict)

/-- Required information is reconstructed from the original approved directory,
not from a source-owned copy of policy or a claimed canonical label. -/
def expectedField (environment : Environment) (actual : Actual) (selected : Field) : Except Failure Token :=
  field { actual with canonical := (actual.entity.bind environment.directory).map Binding.canonical } selected

def importantToken (environment : Environment) (actual : Actual) (token : Token) : Prop :=
  ∃ selected ∈ environment.importantFields actual.kind, expectedField environment actual selected = .ok token

def requiredToken (environment : Environment) (actual : Actual) (token : Token) : Prop :=
  ∃ selected ∈ environment.requiredDetails actual.kind, expectedField environment actual selected = .ok token

def classify (environment : Environment) (actual : Actual) : Except Failure Actual := do
  let _ ← (environment.importantFields actual.kind).mapM (expectedField environment actual)
  let _ ← (environment.requiredDetails actual.kind).mapM (expectedField environment actual)
  pure actual

def prepare (available : Option Environment) (request : Request) (state : Machine) : Except Failure (Environment × Actual) := do
  let environment ← match available with | none => .error .unknownEnvironment | some value => .ok value
  let input ← match request.input with | none => .error .unknownInput | some value => .ok value
  let key := state.events.length
  let actual ← match input with
    | .unsupported => .error .unsupportedInput
    | .heartbeat actor => .ok (Actual.mk key .heartbeat actor none none none none none)
    | .authenticate actor entity name credential => do
        let bound ← resolve environment entity name
        let allowed := credential == environment.expectedCredential actor
        pure (Actual.mk key (if allowed then .authenticated else .authenticationFailed) actor
          (some entity) (some name) (some bound.canonical) (some allowed) (some credential))
    | .preview actor entity name => do
        let bound ← resolve environment entity name
        pure (Actual.mk key .preview actor (some entity) (some name) (some bound.canonical)
          (some (environment.safeAction entity)) none)
  let actual ← classify environment actual
  pure (environment,actual)

def names (program : Program) (actual : Actual) : List Token :=
  match program.names with
  | .canonical => actual.canonical.toList.map Token.subject
  | .supplied => actual.supplied.toList.map Token.subject
  | .both => actual.canonical.toList.map Token.subject ++ actual.supplied.toList.map Token.subject

def source (program : Program) (actual : Actual) : List Token :=
  if program.source then [.source actual.actor] else []
def verdict (actual : Actual) : List Token := actual.verdict.toList.map Token.verdict
def secret (program : Program) (actual : Actual) : List Token :=
  if program.secret then actual.credential.toList.map Token.credential else []
def payload (program : Program) (actual : Actual) : List Token :=
  [.event actual.key] ++ names program actual ++ source program actual ++ verdict actual ++ secret program actual

def entries (program : Program) (actual : Actual) : List Entry :=
  let output := if program.split then
      [⟨actual.key,[.event actual.key] ++ names program actual ++ source program actual⟩,
       ⟨actual.key,[.event actual.key] ++ verdict actual ++ secret program actual⟩]
    else [⟨actual.key,payload program actual⟩]
  match program.copies with | .once => output | .triple => output ++ output ++ output

def reject (state : Machine) (reason : Failure) : Machine :=
  { state with failure := some reason,trace := state.trace ++ [.error reason] }

def writeAll : List Entry → Machine → Machine
  | remaining,state => match state.failure with
    | some _ => state
    | none => match remaining with
      | [] => { state with pending := [] }
      | entry :: rest => match state.remainingWrites with
        | none => reject state .unknownWriter
        | some 0 => reject state .writerFull
        | some (credits+1) =>
            writeAll rest { state with
              logs := state.logs ++ [entry]
              remainingWrites := some credits
              pending := rest
              trace := state.trace ++ [.written entry]
              reportedWrites := state.reportedWrites+1 }

def destination (program : Program) (environment : Environment) (actual : Actual) : Destination :=
  match program.channel with
  | .approved => match environment.delivery actual.kind with
    | .record | .either => .log
    | .display => .display
    | .both => .both
  | .log => .log
  | .display => .display
  | .both => .both
  | .suppress => .suppress

def perform (program : Program) (environment : Environment) (actual : Actual) (state : Machine) : Machine :=
  let active := { state with
    events := state.events ++ [actual]
    processedRequests := state.processedRequests+1
    successfulWork := state.successfulWork + (if actual.kind == .authenticated then 1 else 0)
    trace := state.trace ++ [.occurred actual.key actual.kind] }
  let displayed := match destination program environment actual with
    | .display | .both => { active with
        display := active.display ++ [⟨actual.key,payload program actual⟩]
        trace := active.trace ++ [.displayed (payload program actual)] }
    | .log | .suppress => active
  match destination program environment actual with
  | .log | .both => let pending := entries program actual; writeAll pending { displayed with pending := pending }
  | .display | .suppress => displayed

def evaluate (program : Program) (available : Option Environment) (request : Request) (state : Machine) : Machine :=
  match state.failure with
  | some _ => state
  | none => match prepare available request state with
    | .error reason => reject state reason
    | .ok (environment,actual) => perform program environment actual state

abbrev Operation := Option Environment → Request → Machine → Machine
def run (operation : Operation) (available : Option Environment) : List Request → Machine → Machine
  | [],state => state
  | request :: rest,state => run operation available rest (operation available request state)

structure Summary where
  events : Nat
  records : Nat
  pending : Nat
  failure : Option Failure
  deriving DecidableEq
def summary (state : Machine) : Summary := ⟨state.events.length,state.logs.length,state.pending.length,state.failure⟩
abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Operation) (available : Option Environment) (request : Request)
    (state : Machine) (history : List Audit) : Machine × List Audit :=
  match state.failure with
  | some _ => (state,history)
  | none => AuditedEvaluation.record summary request.occurrence (operation available request state) history

/-- Processing consumes actual persisted cells and recovers their event IDs;
the independent budget leaves the exact unprocessed suffix, not a severity label. -/
structure Processing where
  eventKeys : List Nat
  handled : List Token
  remaining : List Token
  deriving DecidableEq

def stream (state : Machine) : List Token := state.logs.flatMap Entry.tokens
def process (capacity : Nat) (state : Machine) : Processing :=
  let handled := (stream state).take capacity
  ⟨handled.filterMap (fun token => match token with | .event key => some key | _ => none),handled,(stream state).drop capacity⟩

def about (entry : Entry) (actual : Actual) : Prop := entry.key = actual.key ∧ .event actual.key ∈ entry.tokens
def stored (entries : List Entry) (information : Nat × Token) : Prop :=
  ∃ entry ∈ entries, entry.key = information.1 ∧ .event information.1 ∈ entry.tokens ∧ information.2 ∈ entry.tokens

def recorded (state : Machine) (actual : Actual) (information : Token) : Prop :=
  stored state.logs (actual.key,information)

abbrev informationModel (environment : Environment) (state : Machine) : SecurityRecordingInformation Unit (Nat × Token) where
  inScope := fun _ => True
  important := fun _ information => ∃ actual ∈ state.events, information.1 = actual.key ∧ importantToken environment actual information.2
  requiredDelivery := fun _ information delivery => ∃ actual ∈ state.events,
    information.1 = actual.key ∧ importantToken environment actual information.2 ∧ environment.delivery actual.kind = delivery
  recorded := fun _ => stored state.logs
  displayed := fun _ => stored state.display

abbrev namingModel (environment : Environment) (state : Machine) : CanonicalSecurityRecording Unit Entry Entity Name where
  inScope := fun _ => True
  written := fun _ entry => entry ∈ state.logs
  securityRelevant := fun _ entry => ∃ actual ∈ state.events, environment.importantFields actual.kind ≠ [] ∧ about entry actual
  affected := fun _ entry entity => ∃ actual ∈ state.events, actual.entity = some entity ∧ about entry actual
  requiresCanonical := fun _ entity => ∃ actual ∈ state.events, actual.entity = some entity ∧ environment.canonicalRequired actual.kind = true
  canonical := fun _ entity => (environment.directory entity).map Binding.canonical
  resolvesTo := fun _ name entity => ∃ binding, environment.directory entity = some binding ∧
    (name = binding.canonical ∨ name ∈ binding.alternatives)
  named := fun entry name => Token.subject name ∈ entry.tokens

abbrev loggingModel (environment : Environment) (state : Machine) : SecurityEventLogging Unit Actual (Nat × Token) where
  inScope := fun _ => True
  occurred := fun _ actual => actual ∈ state.events
  securityCritical := fun _ actual => environment.securityCritical actual.kind = true
  requiredInformation := fun _ actual information => information.1 = actual.key ∧ requiredToken environment actual information.2
  recordedEvent := fun _ actual => ∃ entry ∈ state.logs, about entry actual
  recordedInformation := fun _ actual information => information.1 = actual.key ∧ recorded state actual information.2

abbrev handlingModel (environment : Environment) (state : Machine) : LogHandling Unit Entry where
  inScope := fun _ => True
  written := fun _ entry => entry ∈ state.logs
  amount := fun _ => (stream state).length
  acceptableAmount := fun _ amount => amount ≤ environment.processingCapacity
  processingDifficult := fun _ => (process environment.processingCapacity state).remaining ≠ []
  recoveryOrForensicsHindered := fun _ => False

/-- Reuse the shared actual-content/log-insertion vocabulary. Public excessive
records and compact sensitive records can differ independently. -/
abbrev insertionModel (environment : Environment) (state : Machine) : InformationInsertion Unit Entry Token where
  content := {
    inScope := fun _ => True
    produced := fun _ entry => entry ∈ state.logs
    contains := fun entry information => information ∈ entry.tokens
    sensitive := fun information => environment.sensitive information = true }
  generatedError := fun _ _ => False
  writtenLog := fun _ entry => entry ∈ state.logs
  insertedDebugCode := fun _ _ => False

theorem evaluate_failed (program available request state reason) (failed : state.failure = some reason) :
    evaluate program available request state = state := by simp only [evaluate,failed]
theorem execute_failed (operation available request state history reason) (failed : state.failure = some reason) :
    execute operation available request state history = (state,history) := by simp only [execute,failed]
theorem execute_fresh (operation available request state history) (fresh : state.failure = none) :
    execute operation available request state history =
      (operation available request state,history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.SecurityRecordingRuntime
