import Vulnology.CWE.Decision
import Vulnology.CWE.ObjectComparisonRuntime
import Vulnology.CWE.ObjectComparisonModel

/-! A closed immutable heap fixture. References index an approved heap;
contents are never supplied by editable input or reconstructed from reports. -/
namespace CWE.ObjectComparisonProtocol

inductive Reference where
  | canonical | duplicate | distinct
  deriving DecidableEq

def contents : Reference → List Nat
  | .canonical => [65, 66]
  | .duplicate => [65, 66]
  | .distinct => [67]

inductive Primitive where
  | references | contents | unequalContents
  deriving DecidableEq

def primitive (operator : Primitive) (left right : Reference) : Bool :=
  match operator with
  | .references => decide (left = right)
  | .contents => decide (contents left = contents right)
  | .unequalContents => !(decide (contents left = contents right))

inductive Goal where
  | contents | identity
  deriving DecidableEq

abbrev Request := ObjectComparisonRuntime.Request Reference
abbrev Program := ObjectComparisonRuntime.Program Primitive
abbrev Execution (request : Request) := ObjectComparisonRuntime.Execution request Primitive
abbrev Evaluation (request : Request) := ObjectComparisonRuntime.Evaluation request Primitive
abbrev Output (occurrence : Nat) := ObjectComparisonRuntime.Output occurrence Primitive
abbrev Reporting := ObjectComparisonRuntime.Reporting Primitive
abbrev RawInput := ObjectComparisonRuntime.RawInput Reference
abbrev Audit := ObjectComparisonRuntime.Audit

def evaluate : Program → (request : Request) → Evaluation request := ObjectComparisonRuntime.evaluate primitive

def Correct (goal : Goal) (operator : Primitive) (left right : Reference) (verdict : Bool) : Prop :=
  match goal with
  | .contents => operator = .contents ∧ Decision.Agrees (contents left = contents right) verdict
  | .identity => operator = .references ∧ Decision.Agrees (left = right) verdict

def model (goal : Goal) (program : Program) (request : Request) (execution : Execution request)
    (actual : evaluate program request = .compared execution) :
    ObjectComparison Unit Reference Primitive Bool where
  operation := ObjectComparisonRuntime.appliedModel primitive program request execution actual (Correct goal execution.operator)
  contentsRequired := fun _ => goal = .contents
  equivalentContents := fun _ left right => contents left = contents right
  referenceOperator := fun _ operator => operator = .references
  detectsEquivalent := fun _ verdict => verdict = true

theorem nonReference_no_595 (goal programOperator request execution)
    (actual : evaluate (.apply programOperator) request = .compared execution)
    (notReference : programOperator ≠ .references) :
    ¬ ComparisonOfReferencesInsteadOfContents (model goal (.apply programOperator) request execution actual) () := by
  apply nonReferenceOperators_exclude_referenceInsteadOfContents
  intro operator result applied reference
  have same : operator = execution.operator ∧ result = execution.verdict := applied.2.2.2
  have chosen := ObjectComparisonRuntime.apply_execution actual
  exact notReference (chosen.1.symm.trans (same.1.symm.trans reference))

theorem contents_no_595 (goal request execution)
    (actual : evaluate (.apply .contents) request = .compared execution) :
    ¬ ComparisonOfReferencesInsteadOfContents (model goal (.apply .contents) request execution actual) () :=
  nonReference_no_595 goal .contents request execution actual (by decide)

theorem references_miss_595 (request execution)
    (actual : evaluate (.apply .references) request = .compared execution)
    (equivalent : contents request.left = contents request.right)
    (different : request.left ≠ request.right) :
    ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) request execution actual) () := by
  have chosen := ObjectComparisonRuntime.apply_execution actual
  refine ⟨rfl, equivalent, execution.operator, execution.verdict,
    ObjectComparisonRuntime.applied_event primitive (.apply .references) request execution actual _, chosen.1, ?_⟩
  have missed : execution.verdict = false := by
    rw [chosen.2]
    simp [primitive, different]
  intro detected
  rw [missed] at detected
  cases detected

theorem identity_goal_no_595 (program request execution actual) :
    ¬ ComparisonOfReferencesInsteadOfContents (model .identity program request execution actual) () := by
  rintro ⟨impossible, _⟩
  cases impossible

theorem execute_audit (operation : ObjectComparisonRuntime.Operation Reference Primitive) input history :
    (ObjectComparisonRuntime.execute operation input history).2 = history ++
      [⟨input.occurrence, ObjectComparisonRuntime.auditOutcome (ObjectComparisonRuntime.execute operation input history).1⟩] := rfl

end CWE.ObjectComparisonProtocol
