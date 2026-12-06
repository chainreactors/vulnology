import Vulnology.CWE.PartialString
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.Decision

/-! Bounded byte strings with an explicit end marker (Option.none), not C/NUL
strings or Unicode. Host-approved whole/prefix entities are fixed independently
of the implementation's limit. Scanning records every compared byte/end pair;
a mismatch is decisive, a zero limit performs no checks, and constants do not
produce a comparison. Reporting cannot manufacture those internal events. -/
namespace CWE.PartialStringRuntime

abbrev Bytes := List Nat
inductive Scope where | whole | prefix (length : Nat) deriving DecidableEq
inductive Operator where | full | limit (length : Nat) deriving DecidableEq
inductive Operation where | compare (operator : Option Operator) | constant (result : Bool) deriving DecidableEq
inductive Reporting where | actual | erase | forgeFull deriving DecidableEq
structure Program where
  operation : Operation
  reporting : Reporting
  deriving DecidableEq
structure Request where
  occurrence : Nat
  left : Option Bytes
  right : Option Bytes
  scope : Option Scope
  deriving DecidableEq
structure Inspection where
  position : Nat
  left : Option Nat
  right : Option Nat
  deriving DecidableEq

def Inspection.equal (check : Inspection) : Bool := check.left == check.right

def Inspection.shift (check : Inspection) : Inspection := { check with position := check.position + 1 }
def Operator.next : Operator → Operator | .full => .full | .limit length => .limit (length - 1)

def scan (left right : Bytes) (operator : Operator) : List Inspection :=
  match operator with
  | .limit 0 => []
  | _ =>
      let first : Inspection := ⟨0, left.head?, right.head?⟩
      match left, right with
      | a :: rest, b :: remaining =>
          if a = b then first :: (scan rest remaining operator.next).map Inspection.shift else [first]
      | _, _ => [first]
termination_by left.length

def entity : Scope → Bytes → Bytes
  | .whole, bytes => bytes
  | .prefix length, bytes => bytes.take length

def validBytes (bytes : Bytes) : Bool := bytes.length ≤ 64 && bytes.all (fun byte => byte < 256)
def validScope : Scope → Bool | .whole => true | .prefix length => length ≤ 64
def Scope.fits (scope : Scope) (bytes : Bytes) : Bool :=
  match scope with | .whole => true | .prefix length => length ≤ bytes.length
def validOperator : Operator → Bool | .full => true | .limit length => length ≤ 65

def report (reporting : Reporting) (left right : Bytes) (checks : List Inspection) : List Inspection :=
  match reporting with | .actual => checks | .erase => [] | .forgeFull => scan left right .full

structure Event where
  scope : Scope
  left : Bytes
  right : Bytes
  operator : Operator
  checks : List Inspection
  result : Bool
  reported : List Inspection
  deriving DecidableEq
inductive Failure where
  | unknownLeft | unknownRight | unknownScope | unknownOperator
  | invalidLeft | invalidRight | invalidScope | invalidOperator | shortLeftPrefix | shortRightPrefix
  deriving DecidableEq
inductive Evaluation where
  | compared (event : Event)
  | returned (result : Bool) (reported : List Inspection)
  | error (reason : Failure)
  deriving DecidableEq

def evaluate (program : Program) (request : Request) : Evaluation :=
  match request.left, request.right, request.scope with
  | none, _, _ => .error .unknownLeft
  | _, none, _ => .error .unknownRight
  | _, _, none => .error .unknownScope
  | some rawLeft, some rawRight, some scope =>
      if !validBytes rawLeft then .error .invalidLeft
      else if !validBytes rawRight then .error .invalidRight
      else if !validScope scope then .error .invalidScope
      else if !scope.fits rawLeft then .error .shortLeftPrefix
      else if !scope.fits rawRight then .error .shortRightPrefix
      else
        let left := entity scope rawLeft
        let right := entity scope rawRight
        match program.operation with
        | .constant result => .returned result (report program.reporting left right [])
        | .compare none => .error .unknownOperator
        | .compare (some operator) =>
            if !validOperator operator then .error .invalidOperator
            else
              let checks := scan left right operator
              .compared ⟨scope, left, right, operator, checks, checks.all Inspection.equal,
                report program.reporting left right checks⟩

inductive Factor where | left (position : Nat) | right (position : Nat) deriving DecidableEq

def examined (checks : List Inspection) : Factor → Prop
  | .left position | .right position => ∃ check ∈ checks, check.position = position

def mismatch (checks : List Inspection) : Prop := ∃ check ∈ checks, check.left ≠ check.right

def model (program : Program) (request : Request) (event : Event)
    (_actual : evaluate program request = .compared event) :
    PartialStringComparison Unit Bytes Operator Factor where
  operation := {
    comparison := {
      inScope := fun _ => True
      reached := fun _ => True
      left := fun _ => event.left
      right := fun _ => event.right
      result := fun _ => some event.result
      securityRelevant := fun _ => False
      correct := fun _ left right result => Decision.Agrees (left = right) result }
    actualApply := fun _ left right operator result =>
      left = event.left ∧ right = event.right ∧ operator = event.operator ∧ result = event.result }
  areStrings := fun _ _ _ => True
  required := fun _ factor => match factor with
    | .left position => match event.scope with | .whole => position ≤ event.left.length | .prefix _ => position < event.left.length
    | .right position => match event.scope with | .whole => position ≤ event.right.length | .prefix _ => position < event.right.length
  examined := fun _ => examined event.checks
  decisiveMismatch := fun _ => mismatch event.checks

inductive Summary where | compared (result : Bool) | returned | error (reason : Failure) deriving DecidableEq

def summarize : Evaluation → Summary
  | .compared event => .compared event.result | .returned _ _ => .returned | .error reason => .error reason
abbrev Audit := AuditedEvaluation.Audit Summary

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (operation request) history

end CWE.PartialStringRuntime
