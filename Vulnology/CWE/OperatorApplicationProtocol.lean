import Vulnology.CWE.OperatorApplicationModel

/-! A fixed interpreted assignment/equality language. The environment owns
intent and provenance; raw inputs cannot change them. Actual expression values,
cell writes and protected branch effects come from the closed evaluator. -/
namespace CWE.OperatorApplicationProtocol

inductive Primitive where
  | assign | equal | notEqual
  deriving DecidableEq

def role : Primitive → OperatorRole
  | .assign => .assignment
  | .equal | .notEqual => .comparison

inductive Value where
  | number (value : Int)
  | boolean (value : Bool)
  deriving DecidableEq

def truth : Value → Bool
  | .number value => value != 0
  | .boolean value => value

def evaluate : Primitive → Int → Int → Int × Value
  | .assign, _, right => (right, .number right)
  | .equal, left, right => (left, .boolean (left == right))
  | .notEqual, left, right => (left, .boolean (left != right))

structure Environment where
  intended : Primitive
  accidental : Bool
  securityRelevant : Bool

structure Request where
  occurrence : Nat
  right : Option Int

inductive Program where
  | reference
  | perform (primitive : Primitive)
  | constant (value : Bool)
  | rejectAll
  deriving DecidableEq

inductive Failure where
  | unknownEnvironment | missingOperand | denied
  deriving DecidableEq

structure Event where
  primitive : Primitive
  left : Int
  right : Int
  after : Int
  value : Value
  deriving DecidableEq

inductive Result where
  | applied (event : Event)
  | returned (value : Bool)
  | error (reason : Failure)
  deriving DecidableEq

inductive AuditOutcome where
  | applied (role : OperatorRole) (branch : Bool)
  | returned (branch : Bool)
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

structure State where
  cell : Int
  protectedCount : Nat
  audit : List Audit
  deriving DecidableEq

/-- The counter is an actual protected branch effect, not a reported label. -/
def perform (primitive : Primitive) (state : State) (right : Int) : State × Result :=
  let result := evaluate primitive state.cell right
  let branch := truth result.2
  ({ state with
      cell := result.1
      protectedCount := state.protectedCount + (if branch then 1 else 0) },
    .applied ⟨primitive, state.cell, right, result.1, result.2⟩)

def run : Program → Option Environment → State → Request → State × Result
  | _, none, state, _ => (state, .error .unknownEnvironment)
  | .rejectAll, some _, state, _ => (state, .error .denied)
  | .constant value, some _, state, _ => (state, .returned value)
  | .reference, some environment, state, request => match request.right with
    | none => (state, .error .missingOperand)
    | some right => perform environment.intended state right
  | .perform primitive, some _, state, request => match request.right with
    | none => (state, .error .missingOperand)
    | some right => perform primitive state right

abbrev Operation := Option Environment → State → Request → State × Result

def outcome : Result → AuditOutcome
  | .applied event => .applied (role event.primitive) (truth event.value)
  | .returned branch => .returned branch
  | .error reason => .error reason

def execute (operation : Operation) (environment : Option Environment)
    (state : State) (request : Request) : State × Result :=
  let result := operation environment state request
  ({ result.1 with audit := result.1.audit ++ [⟨request.occurrence, outcome result.2⟩] }, result.2)

/-- Extensional branch logic differs for at least one approved integer pair.
This does not require the current input to have already exposed that difference. -/
def ChangesLogic (actual intended : Primitive) : Prop :=
  ∃ left right, truth (evaluate actual left right).2 ≠ truth (evaluate intended left right).2

/-- No report supplied by the caller can manufacture application evidence. -/
def model (program : Program) (environment : Environment) (state : State) (request : Request) :
    OperatorLogic Unit Primitive (Int × Int) Value where
  inScope := fun _ => True
  applied := fun _ primitive context value =>
    context.1 = state.cell ∧ request.right = some context.2 ∧
    (run program (some environment) state request).2 =
      .applied ⟨primitive, context.1, context.2,
        (evaluate primitive context.1 context.2).1, value⟩ ∧
    value = (evaluate primitive context.1 context.2).2
  intended := fun _ _ primitive => primitive = environment.intended
  intentUnique := fun _ _ _ _ left right => left.trans right.symm
  role := role
  accidental := fun _ => environment.accidental = true
  securityRelevant := fun _ => environment.securityRelevant = true
  changesLogic := fun _ _ => ChangesLogic

theorem reference_actual_operator {environment state request primitive context value}
    (actual : (model .reference environment state request).applied () primitive context value) :
    primitive = environment.intended := by
  rcases actual with ⟨sameLeft, sameRight, actual, _⟩
  simp only [run, sameRight, perform] at actual
  exact (Event.mk.inj (Result.applied.inj actual)).1.symm

theorem reference_no_480 (environment state request) :
    ¬ IncorrectOperator (model .reference environment state request) () := by
  apply intendedOperators_exclude_480
  intro actual intended context result used expected
  exact reference_actual_operator used |>.trans expected.symm

theorem reference_roles (environment state request actual intended context result)
    (used : (model .reference environment state request).applied () actual context result)
    (expected : (model .reference environment state request).intended () context intended) :
    role actual = role intended := by
  have same := reference_actual_operator used
  change intended = environment.intended at expected
  rw [same, expected]

theorem reference_no_481 (environment state request) :
    ¬ AssignmentInsteadOfComparison (model .reference environment state request).toOperatorApplication () :=
  intendedRoles_exclude_481 (reference_roles environment state request)

theorem reference_no_482 (environment state request) :
    ¬ ComparisonInsteadOfAssignment (model .reference environment state request).toOperatorApplication () :=
  intendedRoles_exclude_482 (reference_roles environment state request)

theorem reference_available (environment state request right) (known : request.right = some right) :
    run .reference (some environment) state request = perform environment.intended state right := by
  simp [run, known]

theorem run_preserves_history (program environment state request) :
    (run program environment state request).1.audit = state.audit := by
  cases environment with
  | none => cases program <;> rfl
  | some environment => cases program with
    | constant _ | rejectAll => rfl
    | reference => cases known : request.right <;> simp [run, known, perform]
    | perform primitive => cases known : request.right <;> simp [run, known, perform]

theorem execute_audit (program environment state request) :
    (execute (run program) environment state request).1.audit = state.audit ++
      [⟨request.occurrence, outcome (execute (run program) environment state request).2⟩] := by
  simp only [execute, run_preserves_history]

end CWE.OperatorApplicationProtocol
