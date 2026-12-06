import Vulnology.CWE.ObjectComparisonOperation

/-! Shared closed execution shell. Each consumer supplies its own approved
primitive interpreter. Input cannot change that interpreter or its policy.
Actual executions are request-indexed and never reconstructed from a report. -/
namespace CWE.ObjectComparisonRuntime

universe u v

structure Request (Entity : Type u) where
  occurrence : Nat
  left : Entity
  right : Entity
  securityRelevant : Bool
  deriving DecidableEq

inductive Program (Operator : Type v) where
  | apply (operator : Operator)
  | constant (value : Bool)
  | reject
  deriving DecidableEq

structure Execution {Entity : Type u} (request : Request Entity) (Operator : Type v) where
  operator : Operator
  verdict : Bool
  deriving DecidableEq

inductive Failure where
  | missingLeft | missingRight | denied
  deriving DecidableEq

inductive Evaluation {Entity : Type u} (request : Request Entity) (Operator : Type v) where
  | compared (execution : Execution request Operator)
  | returned (value : Bool)
  | error (reason : Failure)
  deriving DecidableEq

def evaluate {Entity : Type u} {Operator : Type v}
    (primitive : Operator → Entity → Entity → Bool) (program : Program Operator)
    (request : Request Entity) : Evaluation request Operator :=
  match program with
  | .apply operator => .compared ⟨operator, primitive operator request.left request.right⟩
  | .constant value => .returned value
  | .reject => .error .denied

inductive Reporting (Operator : Type v) where
  | exact | eraseOperator | forgeOperator (operator : Operator) | flipVerdict
  deriving DecidableEq

inductive Return where
  | value (verdict : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Output (occurrence : Nat) (Operator : Type v) where
  result : Return
  reportedOperator : Option Operator
  deriving DecidableEq

def actualOperator {Entity : Type u} {request : Request Entity} {Operator : Type v} :
    Evaluation request Operator → Option Operator
  | .compared execution => some execution.operator
  | .returned _ => none
  | .error _ => none

def actualReturn {Entity : Type u} {request : Request Entity} {Operator : Type v} :
    Evaluation request Operator → Return
  | .compared execution => .value execution.verdict
  | .returned value => .value value
  | .error reason => .error reason

def flipReturn : Return → Return
  | .value value => .value (!value)
  | .error reason => .error reason

def present {Entity : Type u} {request : Request Entity} {Operator : Type v}
    (reporting : Reporting Operator) (evaluation : Evaluation request Operator) : Output request.occurrence Operator :=
  match reporting with
  | .exact => ⟨actualReturn evaluation, actualOperator evaluation⟩
  | .eraseOperator => ⟨actualReturn evaluation, none⟩
  | .forgeOperator operator => ⟨actualReturn evaluation, some operator⟩
  | .flipVerdict => ⟨flipReturn (actualReturn evaluation), actualOperator evaluation⟩

structure RawInput (Entity : Type u) where
  occurrence : Nat
  left : Option Entity
  right : Option Entity
  securityRelevant : Bool
  deriving DecidableEq

inductive AuditOutcome where
  | returned (value : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

def auditOutcome {occurrence : Nat} {Operator : Type v} (output : Output occurrence Operator) : AuditOutcome :=
  match output.result with
  | .value value => .returned value
  | .error reason => .error reason

abbrev Operation (Entity : Type u) (Operator : Type v) :=
  (request : Request Entity) → Output request.occurrence Operator

def execute {Entity : Type u} {Operator : Type v} (operation : Operation Entity Operator)
    (input : RawInput Entity) (history : List Audit) : Output input.occurrence Operator × List Audit :=
  let output := match input.left with
    | none => ⟨.error .missingLeft, none⟩
    | some left => match input.right with
      | none => ⟨.error .missingRight, none⟩
      | some right => operation ⟨input.occurrence, left, right, input.securityRelevant⟩
  (output, history ++ [⟨input.occurrence, auditOutcome output⟩])

/-- The required equality is evidence of this interpreter's actual event.
No Output or reportedOperator can supply it. -/
def appliedModel {Entity : Type u} {Operator : Type v}
    (primitive : Operator → Entity → Entity → Bool) (program : Program Operator)
    (request : Request Entity) (execution : Execution request Operator)
    (_actual : evaluate primitive program request = .compared execution)
    (correct : Entity → Entity → Bool → Prop) : AppliedComparison Unit Entity Operator Bool where
  comparison := {
    inScope := fun _ => True
    reached := fun _ => True
    left := fun _ => request.left
    right := fun _ => request.right
    result := fun _ => some execution.verdict
    securityRelevant := fun _ => request.securityRelevant = true
    correct := fun _ => correct }
  actualApply := fun _ left right operator result =>
    left = request.left ∧ right = request.right ∧ operator = execution.operator ∧ result = execution.verdict

theorem applied_event {Entity : Type u} {Operator : Type v}
    (primitive program request execution actual correct) :
    (appliedModel (Entity := Entity) (Operator := Operator) primitive program request execution actual correct).Applied
      () execution.operator execution.verdict := ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem apply_execution {Entity : Type u} {Operator : Type v}
    {primitive : Operator → Entity → Entity → Bool} {operator request execution}
    (actual : evaluate primitive (.apply operator) request = .compared execution) :
    execution.operator = operator ∧ execution.verdict = primitive operator request.left request.right := by
  cases actual
  exact ⟨rfl, rfl⟩

theorem constant_no_comparison {Entity : Type u} {Operator : Type v}
    (primitive : Operator → Entity → Entity → Bool) (value request execution) :
    evaluate primitive (.constant value) request ≠ .compared execution := by
  intro impossible
  cases impossible

theorem rejected_no_comparison {Entity : Type u} {Operator : Type v}
    (primitive : Operator → Entity → Entity → Bool) (request execution) :
    evaluate primitive .reject request ≠ .compared execution := by
  intro impossible
  cases impossible

theorem execute_audit {Entity : Type u} {Operator : Type v}
    (operation : Operation Entity Operator) (input history) :
    (execute operation input history).2 = history ++
      [⟨input.occurrence, auditOutcome (execute operation input history).1⟩] := rfl

end CWE.ObjectComparisonRuntime
