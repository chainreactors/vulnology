import Vulnology.CWE.BehaviorOrder
import Vulnology.CWE.ControlAuditRuntime

/-! Closed product program: inspect a Boolean input and increment one Nat cell.
The approved order is immutable request context, never inferred from the chosen
layout. Trace constructors carry actual checks/effects, separate from reports.
Unknown context and first errors preserve the exact partial cell and trace. -/
namespace CWE.BehaviorOrderRuntime

inductive Behavior where | inspect | effect deriving DecidableEq
inductive Order where | inspectFirst | effectFirst | either deriving DecidableEq
inductive Layout where | approved | reversed | noop deriving DecidableEq
inductive Reporting where | actual | erase | forgeApproved deriving DecidableEq
structure Program where
  layout : Layout
  reporting : Reporting
  deriving DecidableEq
structure Request where
  occurrence : Nat
  order : Option Order
  input : Option Bool
  cell : Option Nat
  deriving DecidableEq
inductive Failure where | unknownOrder | unknownInput | unknownCell | rejected deriving DecidableEq
inductive Event where
  | inspected (accepted : Bool)
  | incremented (before after : Nat)
  deriving DecidableEq

def Event.behavior : Event → Behavior
  | .inspected _ => .inspect
  | .incremented _ _ => .effect

structure State where
  cell : Option Nat
  trace : List Event
  failure : Option Failure
  deriving DecidableEq

def approved : Order → List Behavior
  | .inspectFirst | .either => [.inspect, .effect]
  | .effectFirst => [.effect, .inspect]

def commands (layout : Layout) (order : Order) : List Behavior :=
  match layout with
  | .approved => approved order
  | .reversed => (approved order).reverse
  | .noop => []

def step (input : Bool) (behavior : Behavior) (state : State) : State :=
  match state.failure with
  | some _ => state
  | none =>
      match behavior with
      | .inspect => { state with
          trace := state.trace ++ [.inspected input]
          failure := if input then none else some .rejected }
      | .effect =>
          match state.cell with
          | none => { state with failure := some .unknownCell }
          | some before => { state with
              cell := some (before + 1)
              trace := state.trace ++ [.incremented before (before + 1)] }

def run (input : Bool) : List Behavior → State → State
  | [], state => state
  | behavior :: rest, state => run input rest (step input behavior state)

structure Evaluation where
  state : State
  reported : List Behavior
  deriving DecidableEq

def evaluate (program : Program) (request : Request) : Evaluation :=
  let initial : State := ⟨request.cell, [], none⟩
  match request.order, request.input, request.cell with
  | none, _, _ => ⟨{ initial with failure := some .unknownOrder }, []⟩
  | _, none, _ => ⟨{ initial with failure := some .unknownInput }, []⟩
  | _, _, none => ⟨{ initial with failure := some .unknownCell }, []⟩
  | some order, some input, some _ =>
      let state := run input (commands program.layout order) initial
      let reported := match program.reporting with
        | .actual => state.trace.map Event.behavior
        | .erase => []
        | .forgeApproved => approved order
      ⟨state, reported⟩

def performed (program : Program) (request : Request) (position : Nat) (behavior : Behavior) : Prop :=
  ∃ event, (event, position) ∈ (evaluate program request).state.trace.zipIdx ∧ event.behavior = behavior

/-- The source interpretation fixes the approved relation to the same original
request. Unknown configuration has no fabricated approved order. -/
def conforms (program : Program) (request : Request) (before : Nat → Nat → Prop) : Prop :=
  match request.order with
  | none => False
  | some .either => True
  | some .inspectFirst => ∀ inspection effect,
      performed program request inspection .inspect → performed program request effect .effect → before inspection effect
  | some .effectFirst => ∀ inspection effect,
      performed program request inspection .inspect → performed program request effect .effect → before effect inspection

def model (program : Program) : ProductBehaviorOrder Request Nat Behavior where
  inScope := fun request => request.order.isSome = true
  feasible := fun _ => True
  performed := performed program
  related := fun request first second =>
    (performed program request first .inspect ∧ performed program request second .effect) ∨
    (performed program request first .effect ∧ performed program request second .inspect)
  order := fun _ => ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩
  correctOrder := conforms program

structure Summary where
  failure : Option Failure
  inspections : Nat
  effects : Nat
  deriving DecidableEq

def summarize (evaluation : Evaluation) : Summary :=
  ⟨evaluation.state.failure,
    (evaluation.state.trace.filter (fun event => event.behavior == .inspect)).length,
    (evaluation.state.trace.filter (fun event => event.behavior == .effect)).length⟩

abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.BehaviorOrderRuntime
