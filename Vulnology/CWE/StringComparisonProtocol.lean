import Vulnology.CWE.Decision
import Vulnology.CWE.ObjectComparisonProtocol
import Vulnology.CWE.StringComparisonModel

/-! Two explicitly approved host environments give the same token different
semantics. Environment/heap/approval are immutable host bindings, absent from
Request and RawInput. This is not a Java/JS or foreign-language frontend. -/
namespace CWE.StringComparisonProtocol

abbrev Reference := ObjectComparisonProtocol.Reference
abbrev contents := ObjectComparisonProtocol.contents
abbrev Primitive := ObjectComparisonProtocol.Primitive

inductive Operator where
  | symbolEq | contentMethod | notEqual
  deriving DecidableEq

def spelling : Operator → String
  | .symbolEq => "=="
  | .contentMethod => ".equals"
  | .notEqual => "!="

inductive Environment where
  | referenceSymbol | contentSymbol
  deriving DecidableEq

def meaning : Environment → Operator → Primitive
  | .referenceSymbol, .symbolEq => .references
  | .referenceSymbol, .contentMethod => .contents
  | .referenceSymbol, .notEqual => .unequalContents
  | .contentSymbol, .symbolEq => .contents
  | .contentSymbol, .contentMethod => .contents
  | .contentSymbol, .notEqual => .unequalContents

def approved : Environment → Operator → Bool
  | .referenceSymbol, .symbolEq => false
  | .referenceSymbol, .contentMethod => true
  | .referenceSymbol, .notEqual => false
  | .contentSymbol, .symbolEq => true
  | .contentSymbol, .contentMethod => true
  | .contentSymbol, .notEqual => false

def primitive (environment : Environment) (operator : Operator) (left right : Reference) : Bool :=
  ObjectComparisonProtocol.primitive (meaning environment operator) left right

abbrev Request := ObjectComparisonRuntime.Request Reference
abbrev Program := ObjectComparisonRuntime.Program Operator
abbrev Execution (request : Request) := ObjectComparisonRuntime.Execution request Operator
abbrev Evaluation (request : Request) := ObjectComparisonRuntime.Evaluation request Operator
abbrev Output (occurrence : Nat) := ObjectComparisonRuntime.Output occurrence Operator
abbrev Reporting := ObjectComparisonRuntime.Reporting Operator
abbrev RawInput := ObjectComparisonRuntime.RawInput Reference
abbrev Audit := ObjectComparisonRuntime.Audit

def evaluate (environment : Environment) : Program → (request : Request) → Evaluation request :=
  ObjectComparisonRuntime.evaluate (primitive environment)

def operation (environment : Environment) (program : Program) (request : Request) (execution : Execution request)
    (actual : evaluate environment program request = .compared execution) :
    AppliedComparison Unit Reference Operator Bool :=
  ObjectComparisonRuntime.appliedModel (primitive environment) program request execution actual
    (fun left right verdict => approved environment execution.operator = true ∧
      Decision.Agrees (contents left = contents right) verdict)

def model (environment : Environment) (program : Program) (request : Request) (execution : Execution request)
    (actual : evaluate environment program request = .compared execution) :
    StringComparison Unit Reference Operator Bool where
  operation := operation environment program request execution actual
  areStrings := fun _ _ _ => True
  approvedOperator := fun _ operator => approved environment operator = true

/-- A conditional object interpretation of this very same execution. It does
not derive 595 merely from a 597 taxonomy relationship. -/
def objectModel (environment : Environment) (program : Program) (request : Request) (execution : Execution request)
    (actual : evaluate environment program request = .compared execution) :
    ObjectComparison Unit Reference Operator Bool where
  operation := operation environment program request execution actual
  contentsRequired := fun _ => True
  equivalentContents := fun _ left right => contents left = contents right
  referenceOperator := fun _ operator => meaning environment operator = .references
  detectsEquivalent := fun _ verdict => verdict = true

theorem approved_no_597 (environment operator request execution)
    (actual : evaluate environment (.apply operator) request = .compared execution)
    (allowed : approved environment operator = true) :
    ¬ WrongOperatorInStringComparison (model environment (.apply operator) request execution actual) () := by
  apply approvedOperators_exclude_wrongStringOperator
  intro actualOperator result applied
  have same : actualOperator = execution.operator ∧ result = execution.verdict := applied.2.2.2
  have chosen := ObjectComparisonRuntime.apply_execution actual
  change approved environment actualOperator = true
  rw [same.1, chosen.1]
  exact allowed

theorem method_no_597 (environment request execution)
    (actual : evaluate environment (.apply .contentMethod) request = .compared execution) :
    ¬ WrongOperatorInStringComparison (model environment (.apply .contentMethod) request execution actual) () :=
  approved_no_597 environment .contentMethod request execution actual (by cases environment <;> rfl)

theorem reference_symbol_is_597 (request : Request) :
    WrongOperatorInStringComparison
      (model .referenceSymbol (.apply .symbolEq) request
        ⟨.symbolEq, primitive .referenceSymbol .symbolEq request.left request.right⟩ rfl) () := by
  refine ⟨trivial, .symbolEq, _, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
  exact Bool.noConfusion

theorem reference_symbol_misses_595 (request execution)
    (actual : evaluate .referenceSymbol (.apply .symbolEq) request = .compared execution)
    (equivalent : contents request.left = contents request.right)
    (different : request.left ≠ request.right) :
    ComparisonOfReferencesInsteadOfContents
      (objectModel .referenceSymbol (.apply .symbolEq) request execution actual) () := by
  have chosen := ObjectComparisonRuntime.apply_execution actual
  refine ⟨trivial, equivalent, execution.operator, execution.verdict,
    ObjectComparisonRuntime.applied_event (primitive .referenceSymbol) (.apply .symbolEq) request execution actual _, ?_, ?_⟩
  · change meaning .referenceSymbol execution.operator = .references
    rw [chosen.1]
    rfl
  · have missed : execution.verdict = false := by
      rw [chosen.2]
      simp [primitive, meaning, ObjectComparisonProtocol.primitive, different]
    intro detected
    rw [missed] at detected
    cases detected

end CWE.StringComparisonProtocol
