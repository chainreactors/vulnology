import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.Subscription

structure Request where
  moment : Nat
  actor : Nat
  choice : Nat
  deriving Lean.FromJson, DecidableEq

inductive Update where | append | replace
  deriving Lean.FromJson, DecidableEq

abbrev Board := List (List Nat)

structure Step extends Request where
  accepted : Bool
  board : Board
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  function : String
  functionSite : Nat
  member : String
  memberSite : Nat
  operation : Update
  guarded : Bool
  members : Nat
  history : List Step
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  function : String
  members : Nat
  requests : List Request
  actor : Nat
  through : Nat
  deriving Lean.FromJson

structure Policy (Requirement : Type) extends Approval where
  requirement : Requirement
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReplay | differentInterpreter | wrongFunction | wrongSite
  | differentWorkload | invalidActor | invalidChoice | invalidPrefix | clockRegression
  | differentOutcome | differentBoard | invalidWindow
  deriving DecidableEq

/-- The selected actor's effective choices at the approved prefix and the actual calls up to it. -/
structure Observation where
  actor : Nat
  events : List Step
  choices : List Nat

def Report.permits (r : Report) (row : List Nat) : Bool := !(r.guarded && !row.isEmpty)

def Update.choices (op : Update) (row : List Nat) (choice : Nat) := match op with
  | .append => row ++ [choice]
  | .replace => [choice]

def transition (r : Report) (board : Board) (s : Step) : Except Error Board :=
  match board[s.actor]? with
  | none => .error .invalidActor
  | some row =>
    if s.choice > 255 then .error .invalidChoice
    else if s.accepted != r.permits row then .error .differentOutcome
    else
      let next := if s.accepted then board.set s.actor (r.operation.choices row s.choice) else board
      if next = s.board then .ok next else .error .differentBoard

def checkHistory (r : Report) (clock : Nat) (board : Board) : List Step → Except Error Board
  | [] => .ok board
  | s :: rest =>
    if s.moment < clock || s.moment > 65535 then .error .clockRegression
    else (transition r board s).bind (fun next => checkHistory r s.moment next rest)

def inspect (r : Report) (source sr rr : String) (p : Approval) : Except Error Observation := do
  if r.format != "witness-python-subscriptions/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReplay
  if !SourceDigest.isSha256 p.interpreter || r.python_sha256 != p.interpreter then throw .differentInterpreter
  if r.function != p.function then throw .wrongFunction
  if r.functionSite >= r.memberSite || !SourceByteSpan.identifier source r.functionSite r.function ||
      !SourceByteSpan.identifier source r.memberSite r.member then throw .wrongSite
  if r.members == 0 || r.members > 32 || p.members != r.members || r.history.length > 32 ||
      r.history.map Step.toRequest != p.requests then throw .differentWorkload
  if p.actor >= r.members then throw .invalidActor
  if p.through > r.history.length then throw .invalidPrefix
  let initial : Board := List.replicate r.members []
  let _ ← checkHistory r 0 initial r.history
  let events := r.history.take p.through
  let observed := match events.getLast? with | none => initial | some s => s.board
  let some choices := observed[p.actor]? | throw .invalidActor
  return ⟨p.actor, events, choices⟩

end CWE.Subscription
