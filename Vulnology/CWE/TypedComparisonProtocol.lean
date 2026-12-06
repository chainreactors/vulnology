import Vulnology.CWE.TypedComparisonModel
import Vulnology.Theories.Decimal

/-! A closed executable typed equality fixture. Actual executions contain
post-conversion operands. Failure and constant return are separate from an
actual comparison. The model requires proof that the chosen Program produced
that very execution; arbitrary returned observations cannot establish it. -/
namespace CWE.TypedComparisonProtocol

inductive TypeTag where
  | integer | natural | text | boolean
  deriving DecidableEq

inductive Value where
  | integer (value : Int)
  | natural (value : Nat)
  | text (value : String)
  | boolean (value : Bool)
  deriving DecidableEq

def Value.typeOf : Value → TypeTag
  | .integer _ => .integer
  | .natural _ => .natural
  | .text _ => .text
  | .boolean _ => .boolean

/-- This operator admits cross-integer/natural equality, without lossy coercion.
Text is not implicitly parsed. Other language operators need another contract. -/
def Compatible (left right : TypeTag) : Prop :=
  left = right ∨ (left = .integer ∧ right = .natural) ∨
    (left = .natural ∧ right = .integer)

instance (left right) : Decidable (Compatible left right) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

inductive Outcome where
  | value (equal : Bool)
  | unreliable
  deriving DecidableEq

/-- Unreliable execution has no invented Boolean result. -/
def compare (left right : Value) : Outcome :=
  match left, right with
  | .integer l, .integer r => .value (l == r)
  | .natural l, .natural r => .value (l == r)
  | .integer l, .natural r => .value (l == (r : Int))
  | .natural l, .integer r => .value ((l : Int) == r)
  | .text l, .text r => .value (l == r)
  | .boolean l, .boolean r => .value (l == r)
  | .integer _, .text _ | .integer _, .boolean _
  | .natural _, .text _ | .natural _, .boolean _
  | .text _, .integer _ | .text _, .natural _ | .text _, .boolean _
  | .boolean _, .integer _ | .boolean _, .natural _ | .boolean _, .text _ => .unreliable

structure Execution where
  left : Value
  right : Value
  outcome : Outcome
  deriving DecidableEq

def primitive (left right : Value) : Execution := ⟨left, right, compare left right⟩

inductive Failure where
  | missingLeft | missingRight | incompatibleTypes
  | invalidLeftInteger | invalidRightInteger
  | unsupportedLeftConversion | unsupportedRightConversion
  | denied
  deriving DecidableEq

inductive Result where
  | compared (execution : Execution)
  | returned (value : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Request where
  occurrence : Nat
  left : Value
  right : Value
  securityRelevant : Bool
  deriving DecidableEq

inductive Program where
  | direct | checked | normalizeIntegers | rejectAll
  | constant (value : Bool)
  deriving DecidableEq

inductive ConversionFailure where
  | invalidInteger | unsupportedType
  deriving DecidableEq

def toInteger : Value → Except ConversionFailure Int
  | .integer value => .ok value
  | .natural value => .ok (value : Int)
  | .text value => match Decimal.parseInteger value.toList with
    | some integer => .ok integer
    | none => .error .invalidInteger
  | .boolean _ => .error .unsupportedType

def leftFailure : ConversionFailure → Failure
  | .invalidInteger => .invalidLeftInteger
  | .unsupportedType => .unsupportedLeftConversion

def rightFailure : ConversionFailure → Failure
  | .invalidInteger => .invalidRightInteger
  | .unsupportedType => .unsupportedRightConversion

def run : Program → Request → Result
  | .direct, request => .compared (primitive request.left request.right)
  | .checked, request =>
    if Compatible request.left.typeOf request.right.typeOf then
      .compared (primitive request.left request.right)
    else .error .incompatibleTypes
  | .normalizeIntegers, request =>
    match toInteger request.left with
    | .error reason => .error (leftFailure reason)
    | .ok left => match toInteger request.right with
      | .error reason => .error (rightFailure reason)
      | .ok right => .compared (primitive (.integer left) (.integer right))
  | .rejectAll, _ => .error .denied
  | .constant value, _ => .returned value

structure RawInput where
  occurrence : Nat
  left : Option Value
  right : Option Value
  securityRelevant : Bool
  deriving DecidableEq

inductive AuditOutcome where
  | compared | unreliable | returned
  | rejected (reason : Failure)
  deriving DecidableEq

def auditOutcome : Result → AuditOutcome
  | .compared execution => match execution.outcome with
    | .value _ => .compared
    | .unreliable => .unreliable
  | .returned _ => .returned
  | .error reason => .rejected reason

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

abbrev Operation := Request → Result

def execute (operation : Operation) (input : RawInput) (history : List Audit) : Result × List Audit :=
  let result := match input.left with
    | none => .error .missingLeft
    | some left => match input.right with
      | none => .error .missingRight
      | some right => operation ⟨input.occurrence, left, right, input.securityRelevant⟩
  (result, history ++ [⟨input.occurrence, auditOutcome result⟩])

/-- Execution-indexed adapter: the proof ties the actual operands/result to
this closed program and this original request. No operands are filled in after
failed conversion, denied execution or a mere returned constant. -/
def model (program : Program) (request : Request) (execution : Execution)
    (_actual : run program request = .compared execution) :
    TypedComparison Unit Value Outcome TypeTag where
  comparison := {
    inScope := fun _ => True
    reached := fun _ => True
    left := fun _ => execution.left
    right := fun _ => execution.right
    result := fun _ => some execution.outcome
    securityRelevant := fun _ => request.securityRelevant = true
    correct := fun _ left right outcome =>
      Compatible left.typeOf right.typeOf ∧ outcome = compare left right }
  typeOf := Value.typeOf
  compatible := fun _ => Compatible

theorem checked_compatible {request execution}
    (actual : run .checked request = .compared execution) :
    Compatible execution.left.typeOf execution.right.typeOf := by
  simp only [run] at actual
  split at actual
  · rename_i compatible
    cases actual
    exact compatible
  · contradiction

theorem normalized_types {request execution}
    (actual : run .normalizeIntegers request = .compared execution) :
    execution.left.typeOf = .integer ∧ execution.right.typeOf = .integer := by
  simp only [run] at actual
  split at actual
  · contradiction
  · split at actual
    · contradiction
    · cases actual; exact ⟨rfl, rfl⟩

theorem checked_no_1024 (request execution)
    (actual : run .checked request = .compared execution) :
    ¬ ComparisonOfIncompatibleTypes (model .checked request execution actual) () :=
  compatibleActualTypes_excludes_1024 (checked_compatible actual)

theorem normalized_no_1024 (request execution)
    (actual : run .normalizeIntegers request = .compared execution) :
    ¬ ComparisonOfIncompatibleTypes (model .normalizeIntegers request execution actual) () :=
  equalActualTypes_excludes_1024 ((normalized_types actual).1.trans (normalized_types actual).2.symm)

theorem constant_no_comparison (value request execution) :
    run (.constant value) request ≠ .compared execution := by
  intro impossible; cases impossible

theorem rejectAll_no_comparison (request execution) :
    run .rejectAll request ≠ .compared execution := by
  intro impossible; cases impossible

theorem direct_defect (request : Request)
    (different : request.left.typeOf ≠ request.right.typeOf)
    (incompatible : ¬ Compatible request.left.typeOf request.right.typeOf) :
    ComparisonOfIncompatibleTypes
      (model .direct request (primitive request.left request.right) rfl) () :=
  ⟨⟨_, trivial, trivial, rfl⟩, different, incompatible⟩

theorem execute_audit (operation input history) :
    (execute operation input history).2 = history ++
      [⟨input.occurrence, auditOutcome (execute operation input history).1⟩] := rfl

end CWE.TypedComparisonProtocol
