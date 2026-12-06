import Vulnology.CWE.IntegerRange
import Vulnology.CWE.IntegerShiftModel

/-! An unsigned finite-word fixture with explicit actual execution outcomes.
The reference performs only counts in [0,width), with a positive width and
representable operand. A deliberately unchecked sink records an undefined
execution for invalid counts, without inventing a machine result. This chosen
language interpretation does not universalize architecture-dependent behavior.
Actual effects are indexed by the entire original request; unknown observations
are separate analysis errors. Audit records carry no operand/count/result. -/
namespace CWE.IntegerShiftProtocol

abbrev Direction := BitwiseShiftDirection

/-- Fixture execution budget, not a restriction on the abstract CWE. -/
def maximumWidth : Nat := 64

def unsignedRange (width : Nat) : IntegerRange :=
  ⟨0, 2 ^ width - 1, by
    have positive := Int.pow_pos (m := width) (by decide : 0 < (2 : Int))
    omega⟩

local instance (range : IntegerRange) (value : Int) : Decidable (range.Contains value) :=
  inferInstanceAs (Decidable (range.lower ≤ value ∧ value ≤ range.upper))

structure Word where
  width : Nat
  positiveWidth : 0 < width
  value : Int
  representable : (unsignedRange width).Contains value

structure Request where
  occurrence : Nat
  width : Nat
  operand : Int
  direction : Direction
  amount : Int
  deriving DecidableEq

structure OperandEvidence (request : Request) : Type where
  positiveWidth : 0 < request.width
  supportedWidth : request.width ≤ maximumWidth
  representable : (unsignedRange request.width).Contains request.operand

def OperandEvidence.word {request : Request} (evidence : OperandEvidence request) : Word :=
  ⟨request.width, evidence.positiveWidth, request.operand, evidence.representable⟩

def ValidCount (request : Request) : Prop := 0 ≤ request.amount ∧ request.amount < (request.width : Int)

instance (request) : Decidable (ValidCount request) := inferInstanceAs (Decidable (_ ∧ _))

/-- Fin prevents evaluation from using a negative-toNat default or an
unbounded exponent for an over-width count. -/
def count (request : Request) (valid : ValidCount request) : Fin request.width :=
  ⟨request.amount.toNat, by have := valid.1; have := valid.2; omega⟩

def definedValue (request : Request) (valid : ValidCount request) : Int :=
  let amount := count request valid
  (unsignedRange request.width).wrap (match request.direction with
    | .left => request.operand * 2 ^ amount.val
    | .right => request.operand / 2 ^ amount.val)

theorem definedValue_representable (request valid) :
    (unsignedRange request.width).Contains (definedValue request valid) :=
  IntegerRange.wrap_in_range _ _

inductive Outcome where
  | value (result : Int)
  | undefined
  deriving DecidableEq

structure Execution (request : Request) where
  operand : OperandEvidence request
  outcome : Outcome

inductive Failure where
  | invalidWidth | operandOutOfRange | negativeShift | overWidthShift
  deriving DecidableEq

inductive Result (request : Request) where
  | executed (execution : Execution request)
  | error (reason : Failure)

abbrev Operation := (request : Request) → Result request

def readOperand (request : Request) : Except Failure (OperandEvidence request) :=
  if supported : 0 < request.width ∧ request.width ≤ maximumWidth then
    if fits : (unsignedRange request.width).Contains request.operand then .ok ⟨supported.1, supported.2, fits⟩
    else .error .operandOutOfRange
  else .error .invalidWidth

/-- An actual unsigned sink under this fixture's chosen language semantics.
Invalid counts execute with undefined outcome; no result is silently returned. -/
def primitive (request : Request) (operand : OperandEvidence request) : Result request :=
  if valid : ValidCount request then .executed ⟨operand, .value (definedValue request valid)⟩
  else .executed ⟨operand, .undefined⟩

def repaired (request : Request) : Result request :=
  match readOperand request with
  | .error reason => .error reason
  | .ok operand =>
    if valid : ValidCount request then .executed ⟨operand, .value (definedValue request valid)⟩
    else if request.amount < 0 then .error .negativeShift else .error .overWidthShift

def unchecked (request : Request) : Result request :=
  match readOperand request with
  | .error reason => .error reason
  | .ok operand => primitive request operand

def maximumOnly (request : Request) : Result request :=
  match readOperand request with
  | .error reason => .error reason
  | .ok operand =>
    if request.amount < (request.width : Int) then primitive request operand else .error .overWidthShift

def allowWidth (request : Request) : Result request :=
  match readOperand request with
  | .error reason => .error reason
  | .ok operand =>
    if 0 ≤ request.amount ∧ request.amount ≤ (request.width : Int) then primitive request operand
    else if request.amount < 0 then .error .negativeShift else .error .overWidthShift

/-- Deliberate result-corruption mutation: safe counts alone do not establish
that an implementation computed the requested result. -/
def wrongValue (request : Request) : Result request :=
  match repaired request with
  | .error reason => .error reason
  | .executed execution => .executed { execution with outcome := .value 0 }

inductive AuditResult where
  | completed | undefinedShift
  | rejected (reason : Failure)
  deriving DecidableEq

def Result.audit {request} : Result request → AuditResult
  | .error reason => .rejected reason
  | .executed execution => match execution.outcome with
    | .value _ => .completed
    | .undefined => .undefinedShift

structure Audit where
  occurrence : Nat
  result : AuditResult
  deriving DecidableEq

def execute (operation : Operation) (request : Request) (history : List Audit) : Result request × List Audit :=
  let result := operation request
  (result, history ++ [⟨request.occurrence, result.audit⟩])

/-- External observation, including its original argument tuple, remains
unbound until interpreted. Unknown outcome is not a known undefined outcome. -/
structure UnboundExecution where
  request : Request
  outcome : Option Outcome
  deriving DecidableEq

inductive ObservationFailure where
  | unknownExecution | requestMismatch | invalidOperand | unknownOutcome
  deriving DecidableEq

def interpretObserved (request : Request) (observed : Option UnboundExecution) :
    Except ObservationFailure (Execution request) :=
  match observed with
  | none => .error .unknownExecution
  | some output =>
    if output.request = request then
      match readOperand request with
      | .error _ => .error .invalidOperand
      | .ok operand => match output.outcome with
        | none => .error .unknownOutcome
        | some outcome => .ok ⟨operand, outcome⟩
    else .error .requestMismatch

inductive ObservationAudit where
  | observed | error (reason : ObservationFailure)
  deriving DecidableEq

def observationAudit {request} : Except ObservationFailure (Execution request) → ObservationAudit
  | .ok _ => .observed
  | .error reason => .error reason

def observe (request : Request) (observed : Option UnboundExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Execution request) × List (Nat × ObservationAudit) :=
  let result := interpretObserved request observed
  (result, history ++ [(request.occurrence, observationAudit result)])

def model (operation : Operation) (request : Request) : IntegerShift Unit Word where
  inScope := fun _ => True
  executed := fun _ word direction amount => ∃ execution, operation request = .executed execution ∧
    word = execution.operand.word ∧ direction = request.direction ∧ amount = request.amount
  bits := Word.width
  positiveWidth := Word.positiveWidth

theorem repaired_execution {request execution} (performed : repaired request = .executed execution) :
    ∃ valid : ValidCount request, execution.outcome = .value (definedValue request valid) := by
  unfold repaired at performed
  split at performed
  · contradiction
  · split at performed
    · rename_i valid
      cases performed
      exact ⟨valid, rfl⟩
    · split at performed <;> contradiction

theorem repaired_count_valid {request execution} (performed : repaired request = .executed execution) :
    ValidCount request := (repaired_execution performed).choose

theorem repaired_executes_valid (request)
    (supported : 0 < request.width ∧ request.width ≤ maximumWidth)
    (fits : (unsignedRange request.width).Contains request.operand) (valid : ValidCount request) :
    ∃ execution, repaired request = .executed execution ∧ execution.outcome = .value (definedValue request valid) := by
  refine ⟨⟨⟨supported.1, supported.2, fits⟩, .value (definedValue request valid)⟩, ?_, rfl⟩
  simp [repaired, readOperand, supported, fits, valid]

theorem operand_valid {request} (operand : OperandEvidence request) :
    0 < request.width ∧ (unsignedRange request.width).Contains request.operand :=
  ⟨operand.positiveWidth, operand.representable⟩

theorem execute_preserves_history (operation request history) :
    List.IsPrefix history (execute operation request history).2 :=
  ⟨[⟨request.occurrence, (operation request).audit⟩], rfl⟩

theorem execute_retains_error {operation request history reason} (failed : operation request = .error reason) :
    (execute operation request history).2 = history ++ [⟨request.occurrence, .rejected reason⟩] := by
  simp [execute, failed, Result.audit]

end CWE.IntegerShiftProtocol
