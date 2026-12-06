import Vulnology.CWE.ObservableDiscrepancyCore
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput

/-! Closed counterfactual experiments over two explicitly known worlds. Account
presence comes from a unique actual table lookup, password decisions from an
actual comparison, and response/behavior/internal/time views from executed
instruction events. Each advance executes one instruction and increments one
abstract tick. This is an executable cost model, not wall-clock certification.
All evidence checks finish before any instruction is executed. -/
namespace CWE.ObservableDiscrepancyRuntime

inductive Focus where | account | product deriving DecidableEq, BEq
inductive Information where | account (present : Bool) | product (identity : Nat) deriving DecidableEq, BEq
inductive Channel where | response | behavior | internal | timing deriving DecidableEq, BEq
inductive Side where | primary | alternate deriving DecidableEq, BEq
structure Input where
  username : Nat
  password : Nat
  deriving DecidableEq, BEq
structure World where
  product : Nat
  accounts : List (Nat × Nat)
  input : Input
  deriving DecidableEq
structure Program where
  verboseResponse : Bool
  alwaysCompare : Bool
  progress : Bool
  fingerprint : Option Nat
  deriving DecidableEq
structure ProductImplementation where
  identity : Nat
  program : Program
  deriving DecidableEq
abbrev Catalog := List (Nat × Program)

def repaired : Program := ⟨false, true, false, none⟩
def repairedCatalog : Catalog := [(0, repaired), (1, repaired)]
structure Policy where
  actor : Nat
  requiresSame : Bool
  hideIdentity : Bool
  outsideSphere : Bool
  sensitive : Bool
  securityRelevant : Bool
  responseAccess : Bool
  behaviorAccess : Bool
  internalAccess : Bool
  timingAccess : Bool
  authorization : List ((Nat × Information) × Bool)
  deriving DecidableEq
structure Request where
  occurrence : Nat
  left : Option World
  right : Option World
  actor : Option Nat
  focus : Option Focus
  policy : Option Policy
  deriving DecidableEq
inductive Failure where
  | unknownLeft | unknownRight | unknownActor | unknownFocus | unknownPolicy | actorMismatch
  | unknownProduct | ambiguousProduct | ambiguousAccount | unknownAuthorization | ambiguousAuthorization
  deriving DecidableEq

abbrev require (failure : Failure) : Option α → Except Failure α :=
  CheckedInput.require failure

abbrev lookupUnique [BEq Key] (missing ambiguous : Failure) (key : Key) (entries : List (Key × Value)) : Except Failure Value :=
  CheckedInput.lookupUnique missing ambiguous key entries

/-- An absent entry in a known complete table is known absence, not unknown
information. Multiple entries are rejected even if their passwords coincide. -/
def lookupAccount (username : Nat) (accounts : List (Nat × Nat)) : Except Failure (Option Nat) :=
  match accounts.filter (fun entry => entry.1 == username) with
  | [] => .ok none | [entry] => .ok (some entry.2) | _ => .error .ambiguousAccount

structure ReadyWorld where
  world : World
  program : Program
  deriving DecidableEq

def ReadyWorld.storedPassword (ready : ReadyWorld) : Option Nat :=
  (ready.world.accounts.find? (fun entry => entry.1 == ready.world.input.username)).map Prod.snd

def resolve (catalog : Catalog) (world : World) : Except Failure ReadyWorld := do
  let program ← lookupUnique .unknownProduct .ambiguousProduct world.product catalog
  let _ ← lookupAccount world.input.username world.accounts
  pure ⟨world, program⟩

def fact (focus : Focus) (ready : ReadyWorld) : Information :=
  match focus with | .account => .account ready.storedPassword.isSome | .product => .product ready.world.product

structure Prepared where
  left : ReadyWorld
  right : ReadyWorld
  actor : Nat
  focus : Focus
  policy : Policy
  leftAuthorization : Bool
  rightAuthorization : Bool
  deriving DecidableEq

def Prepared.world (prepared : Prepared) : Side → ReadyWorld
  | .primary => prepared.left | .alternate => prepared.right

def prepare (catalog : Catalog) (request : Request) : Except Failure Prepared := do
  let left ← require .unknownLeft request.left
  let right ← require .unknownRight request.right
  let actor ← require .unknownActor request.actor
  let focus ← require .unknownFocus request.focus
  let policy ← require .unknownPolicy request.policy
  if actor ≠ policy.actor then throw .actorMismatch
  let left ← resolve catalog left
  let right ← resolve catalog right
  let leftAuthorization ← lookupUnique .unknownAuthorization .ambiguousAuthorization (actor, fact focus left) policy.authorization
  let rightAuthorization ← lookupUnique .unknownAuthorization .ambiguousAuthorization (actor, fact focus right) policy.authorization
  pure ⟨left, right, actor, focus, policy, leftAuthorization, rightAuthorization⟩

inductive Phase where | lookup | compare deriving DecidableEq, BEq
structure Component where
  phase : Phase
  outcome : Bool
  deriving DecidableEq
inductive Behavior where | progress | notice (value : Nat) | close deriving DecidableEq, BEq
inductive Event where
  | lookup (found : Bool) | compare (matched : Bool)
  | progress | notice (value : Nat) | respond (content : List Nat) | finish (accepted : Bool)
  deriving DecidableEq
structure Trace where
  tick : Nat
  events : List Event
  result : Bool
  deriving DecidableEq

def initial : Trace := ⟨0, [], false⟩
def advance (event : Event) (trace : Trace) : Trace :=
  ⟨trace.tick + 1, trace.events ++ [event], trace.result⟩

def run (ready : ReadyWorld) : Trace :=
  let stored := ready.storedPassword
  let present := stored.isSome
  let started := advance (.lookup present) initial
  let doCompare := ready.program.alwaysCompare || present
  let matched := if doCompare then some ready.world.input.password == stored else false
  let checked := if doCompare then advance (.compare matched) started else started
  let result := present && matched
  let progressing := if ready.program.progress && present then advance .progress checked else checked
  let identified := match ready.program.fingerprint with
    | none => progressing | some value => advance (.notice value) progressing
  let response := if result then [12] else if ready.program.verboseResponse then
    if present then [11] else [10] else [9]
  let responded := advance (.respond response) identified
  { advance (.finish result) responded with result := result }

def Trace.components (trace : Trace) : List Component :=
  trace.events.filterMap fun event => match event with
    | .lookup found => some ⟨.lookup, found⟩ | .compare matched => some ⟨.compare, matched⟩ | _ => none

def Trace.behavior (trace : Trace) : List Behavior :=
  trace.events.filterMap fun event => match event with
    | .progress => some .progress | .notice value => some (.notice value) | .finish _ => some .close | _ => none

def Trace.responses (trace : Trace) : List (List Nat) :=
  trace.events.filterMap fun event => match event with | .respond content => some content | _ => none

def combine (components : List Component) : Bool := components.all Component.outcome

inductive Observation where
  | response (messages : List (List Nat)) | behavior (events : List Behavior)
  | internal (phases : List Phase) | timing (ticks : Nat)
  deriving DecidableEq, BEq

def view (channel : Channel) (trace : Trace) : Observation :=
  match channel with
  | .response => .response trace.responses
  | .behavior => .behavior trace.behavior
  | .internal => .internal (trace.components.map Component.phase)
  | .timing => .timing trace.tick

def allowed (policy : Policy) : Channel → Bool
  | .response => policy.responseAccess | .behavior => policy.behaviorAccess
  | .internal => policy.internalAccess | .timing => policy.timingAccess

structure Completed where
  left : Trace
  right : Trace
  deriving DecidableEq

def Completed.trace (completed : Completed) : Side → Trace
  | .primary => completed.left | .alternate => completed.right

inductive Evaluation where
  | done (prepared : Prepared) (completed : Completed) | error (reason : Failure)
  deriving DecidableEq

def evaluate (catalog : Catalog) (request : Request) : Evaluation :=
  match prepare catalog request with
  | .error reason => .error reason
  | .ok prepared => .done prepared ⟨run prepared.left, run prepared.right⟩

/-- The audit never copies worlds, account/password data, observations, ticks,
product/actor identities or the state fact that the experiment distinguishes. -/
inductive Summary where | done | error (reason : Failure) deriving DecidableEq

def summarize : Evaluation → Summary
  | .done _ _ => .done | .error reason => .error reason
abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.ObservableDiscrepancyRuntime
