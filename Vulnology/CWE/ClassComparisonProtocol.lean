import Vulnology.CWE.Decision
import Vulnology.CWE.ObjectComparisonRuntime
import Vulnology.CWE.ClassComparisonModel

/-! Closed approved loaded-class universe. Distinct loader identities may share
one class name. Input provides class tokens, never an editable claimed name. -/
namespace CWE.ClassComparisonProtocol

inductive ClassToken where
  | primary | plugin | unrelated
  deriving DecidableEq

def loader : ClassToken → Nat
  | .primary => 1
  | .plugin => 2
  | .unrelated => 1

def className : ClassToken → List Nat
  | .primary => [87]
  | .plugin => [87]
  | .unrelated => [88]

inductive Operator where
  | identity | classNames
  deriving DecidableEq

def primitive (operator : Operator) (left right : ClassToken) : Bool :=
  match operator with
  | .identity => decide (left = right)
  | .classNames => decide (className left = className right)

abbrev Request := ObjectComparisonRuntime.Request ClassToken
abbrev Program := ObjectComparisonRuntime.Program Operator
abbrev Execution (request : Request) := ObjectComparisonRuntime.Execution request Operator
abbrev Evaluation (request : Request) := ObjectComparisonRuntime.Evaluation request Operator
abbrev Output (occurrence : Nat) := ObjectComparisonRuntime.Output occurrence Operator
abbrev Reporting := ObjectComparisonRuntime.Reporting Operator
abbrev RawInput := ObjectComparisonRuntime.RawInput ClassToken
abbrev Audit := ObjectComparisonRuntime.Audit

def evaluate : Program → (request : Request) → Evaluation request := ObjectComparisonRuntime.evaluate primitive

def model (program : Program) (request : Request) (execution : Execution request)
    (actual : evaluate program request = .compared execution) :
    ClassComparison Unit ClassToken Operator Bool where
  operation := ObjectComparisonRuntime.appliedModel primitive program request execution actual
    (fun left right verdict => execution.operator = .identity ∧ Decision.Agrees (left = right) verdict)
  areClasses := fun _ _ _ => True
  classNameOperator := fun _ operator => operator = .classNames

theorem identity_no_486 (request execution)
    (actual : evaluate (.apply .identity) request = .compared execution) :
    ¬ ComparisonOfClassesByName (model (.apply .identity) request execution actual) () := by
  apply nonNameOperators_exclude_classNameComparison
  intro operator result applied names
  have same : operator = execution.operator ∧ result = execution.verdict := applied.2.2.2
  have chosen := ObjectComparisonRuntime.apply_execution actual
  have impossible : Operator.identity = .classNames := chosen.1.symm.trans (same.1.symm.trans names)
  cases impossible

theorem names_are_486 (request : Request) :
    ComparisonOfClassesByName
      (model (.apply .classNames) request ⟨.classNames, primitive .classNames request.left request.right⟩ rfl) () :=
  ⟨trivial, .classNames, _, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl⟩

end CWE.ClassComparisonProtocol
