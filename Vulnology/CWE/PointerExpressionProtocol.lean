import Vulnology.Theories.Material
import Vulnology.CWE.PointerExpressionModel

/-! A closed pointer-expression interpreter, with explicit lifetime-instance
provenance, byte/element units and chosen undefined-operation semantics.
No host pointer is dereferenced. The host approves linkage to the source ABI,
original operands, intended byte API and allocation instances. -/
namespace CWE.PointerExpressionProtocol

structure Pointer where
  allocation : Nat
  offset : Int
  extent : Nat
  stride : Nat
  deriving DecidableEq, Lean.FromJson

structure Environment where
  pointerBytes : Nat
  deriving DecidableEq

inductive Action where
  | dataSize (pointer : Pointer)
  | advanceBytes (pointer : Pointer) (amount : Int)
  | sizeFromPointers (left right : Pointer)
  deriving DecidableEq

structure Request where
  occurrence : Nat
  action : Action
  deriving DecidableEq

structure Policy where
  usePointerSize : Bool
  scaleByteAmount : Bool
  rejectOutside : Bool
  rejectForeignChunk : Bool
  deriving DecidableEq

inductive Program where
  | interpret (policy : Policy)
  | constant (value : Int)
  | rejectAll
  deriving DecidableEq

def repaired : Program := .interpret ⟨false, false, true, true⟩
def pointerSize : Program := .interpret ⟨true, false, true, true⟩
def elementScaled : Program := .interpret ⟨false, true, false, true⟩
def foreignDifference : Program := .interpret ⟨false, false, true, false⟩

inductive Event where
  | sizeOfPointer (pointer : Pointer)
  | sizeOfPointee (pointer : Pointer)
  | advanced (pointer : Pointer) (amount : Int) (stride : Nat)
  | subtracted (left right : Pointer)
  deriving DecidableEq

inductive Outcome where
  | value (result : Int)
  | undefined
  deriving DecidableEq

def Outcome.value? : Outcome → Option Int
  | .value result => some result
  | .undefined => none

structure Execution where
  event : Event
  outcome : Outcome
  deriving DecidableEq

inductive Failure where
  | unknownEnvironment | missingAction | invalidPointerWidth | invalidPointeeSize
  | invalidPointer | outsideAllocation | foreignAllocation | incompatibleStride
  | inconsistentAllocation | denied
  deriving DecidableEq

inductive Result where
  | executed (execution : Execution)
  | returned (value : Int)
  | error (reason : Failure)
  deriving DecidableEq

/-- One-past is allowed for formation/subtraction, without claiming a valid
read there. This fixture's pointers identify one typed allocation instance. -/
def PositionValid (pointer : Pointer) (offset : Int) : Prop :=
  0 ≤ offset ∧ offset ≤ (pointer.extent : Int)

instance (pointer offset) : Decidable (PositionValid pointer offset) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Valid (pointer : Pointer) : Prop :=
  0 < pointer.stride ∧ PositionValid pointer pointer.offset ∧
    pointer.offset % (pointer.stride : Int) = 0

instance (pointer) : Decidable (Valid pointer) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- sizeof concerns types, including unevaluated pointer expressions. It does
not require dereferencing the pointer or a live value at its offset. -/
def query (policy : Policy) (environment : Environment) (pointer : Pointer) : Result :=
  if 0 < pointer.stride then
    if policy.usePointerSize then .executed ⟨.sizeOfPointer pointer, .value (environment.pointerBytes : Int)⟩
    else .executed ⟨.sizeOfPointee pointer, .value (pointer.stride : Int)⟩
  else .error .invalidPointeeSize

def advance (policy : Policy) (pointer : Pointer) (amount : Int) : Result :=
  if Valid pointer then
    let stride := if policy.scaleByteAmount then pointer.stride else 1
    let position := pointer.offset + amount * (stride : Int)
    if PositionValid pointer position then .executed ⟨.advanced pointer amount stride, .value position⟩
    else if policy.rejectOutside then .error .outsideAllocation
    else .executed ⟨.advanced pointer amount stride, .undefined⟩
  else .error .invalidPointer

def distance (policy : Policy) (left right : Pointer) : Result :=
  if Valid left ∧ Valid right then
    if left.stride = right.stride then
      if left.allocation = right.allocation then
        if left.extent = right.extent then
          .executed ⟨.subtracted left right, .value ((right.offset - left.offset) / (left.stride : Int))⟩
        else .error .inconsistentAllocation
      else if policy.rejectForeignChunk then .error .foreignAllocation
      else .executed ⟨.subtracted left right, .undefined⟩
    else .error .incompatibleStride
  else .error .invalidPointer

def run : Program → Environment → Request → Result
  | .constant value, _, _ => .returned value
  | .rejectAll, _, _ => .error .denied
  | .interpret policy, environment, request =>
    if 0 < environment.pointerBytes then
      match request.action with
      | .dataSize pointer => query policy environment pointer
      | .advanceBytes pointer amount => advance policy pointer amount
      | .sizeFromPointers left right => distance policy left right
    else .error .invalidPointerWidth

structure RawInput where
  occurrence : Nat
  action : Option Action
  deriving DecidableEq

inductive AuditOutcome where
  | completed | undefined | returned
  | rejected (reason : Failure)
  deriving DecidableEq

def auditOutcome : Result → AuditOutcome
  | .executed execution => match execution.outcome with
    | .value _ => .completed
    | .undefined => .undefined
  | .returned _ => .returned
  | .error reason => .rejected reason

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

abbrev Operation := Environment → Request → Result

def execute (operation : Operation) (environment : Option Environment) (input : RawInput)
    (history : List Audit) : Result × List Audit :=
  let result := match environment with
    | none => .error .unknownEnvironment
    | some environment => match input.action with
      | none => .error .missingAction
      | some action => operation environment ⟨input.occurrence, action⟩
  (result, history ++ [⟨input.occurrence, auditOutcome result⟩])

/-- Only the closed interpreter supplies executions. Unknown environment and
rejected operations have none; undefined is an actual known outcome. -/
def Actual (program : Program) (environment : Environment) (request : Request)
    (event : Event) (outcome : Outcome) : Prop :=
  run program environment request = .executed ⟨event, outcome⟩

def sizeModel (program : Program) (environment : Environment) (request : Request) : PointerSizeQuery Unit Pointer where
  inScope := fun _ => True
  evaluatesPointerSize := fun _ pointer => ∃ outcome, Actual program environment request (.sizeOfPointer pointer) outcome
  intendedPointeeSize := fun _ pointer => request.action = .dataSize pointer

def calculation (program : Program) (environment : Environment) (request : Request) : Calculation Unit (Option Int) where
  inScope := fun _ => True
  produced := fun _ result => ∃ execution,
    run program environment request = .executed execution ∧ execution.outcome.value? = result
  correct := fun _ result => ∃ execution,
    run repaired environment request = .executed execution ∧ execution.outcome.value? = result
  consumed := fun _ _ _ => False

def scaleModel (program : Program) (environment : Environment) (request : Request) : PointerScaling Unit Pointer where
  calculation := calculation program environment request
  scaled := fun _ pointer amount stride result => ∃ outcome,
    Actual program environment request (.advanced pointer amount stride) outcome ∧ outcome.value? = result
  scaledProduced := by
    rintro occurrence pointer amount stride result ⟨outcome, actual, value⟩
    exact ⟨⟨.advanced pointer amount stride, outcome⟩, actual, value⟩
  intendedStride := fun _ _ _ => 1

def subtractionModel (program : Program) (environment : Environment) (request : Request) : PointerSubtraction Unit Pointer Nat where
  inScope := fun _ => True
  subtracts := fun _ left right => ∃ outcome, Actual program environment request (.subtracted left right) outcome
  determinesSize := fun _ left right => request.action = .sizeFromPointers left right
  allocation := Pointer.allocation

theorem execute_audit (operation environment input history) :
    (execute operation environment input history).2 = history ++
      [⟨input.occurrence, auditOutcome (execute operation environment input history).1⟩] := rfl

end CWE.PointerExpressionProtocol

namespace CWE.PointerExpressionProtocol

def Event.Checked : Event → Prop
  | .sizeOfPointer _ => False
  | .sizeOfPointee _ => True
  | .advanced _ _ stride => stride = 1
  | .subtracted left right => left.allocation = right.allocation

theorem query_event {policy environment pointer execution}
    (actual : query policy environment pointer = .executed execution) :
    execution.event = if policy.usePointerSize then .sizeOfPointer pointer else .sizeOfPointee pointer := by
  unfold query at actual
  split at actual
  · split at actual <;> cases actual <;> simp_all
  · contradiction

theorem advance_event {policy pointer amount execution}
    (actual : advance policy pointer amount = .executed execution) :
    execution.event = .advanced pointer amount (if policy.scaleByteAmount then pointer.stride else 1) := by
  by_cases valid : Valid pointer
  · by_cases scaled : policy.scaleByteAmount = true
    all_goals
      by_cases position : PositionValid pointer
        (pointer.offset + amount * (if policy.scaleByteAmount then pointer.stride else 1))
      all_goals
        by_cases outside : policy.rejectOutside = true
        all_goals simp_all [advance] <;> cases actual <;> rfl
  · simp [advance, valid] at actual

theorem distance_event {policy left right execution}
    (actual : distance policy left right = .executed execution) :
    execution.event = .subtracted left right := by
  unfold distance at actual
  split at actual
  · split at actual
    · split at actual
      · split at actual
        · cases actual; rfl
        · contradiction
      · split at actual
        · contradiction
        · cases actual; rfl
    · contradiction
  · contradiction

theorem distance_same_chunk {policy left right execution}
    (checked : policy.rejectForeignChunk = true)
    (actual : distance policy left right = .executed execution) :
    left.allocation = right.allocation := by
  unfold distance at actual
  split at actual
  · split at actual
    · split at actual
      · assumption
      · simp_all
    · contradiction
  · contradiction

theorem repaired_checked_event {environment request execution}
    (actual : run repaired environment request = .executed execution) : execution.event.Checked := by
  simp only [repaired, run] at actual
  split at actual
  · cases action : request.action with
    | dataSize pointer =>
      simp only [action] at actual
      rw [query_event actual]
      trivial
    | advanceBytes pointer amount =>
      simp only [action] at actual
      rw [advance_event actual]
      rfl
    | sizeFromPointers left right =>
      simp only [action] at actual
      rw [distance_event actual]
      exact distance_same_chunk rfl actual
  · contradiction

theorem repaired_no_467 (environment request) :
    ¬ SizeofPointerInsteadOfPointee (sizeModel repaired environment request) () := by
  apply intendedQueriesUsePointeeSize_excludes_467
  rintro pointer _ ⟨outcome, actual⟩
  exact repaired_checked_event actual

theorem repaired_no_468 (environment request) :
    ¬ IncorrectPointerScaling (scaleModel repaired environment request) () := by
  apply intendedPointerScales_exclude_468
  rintro pointer amount stride result ⟨outcome, actual, _⟩
  exact repaired_checked_event actual

theorem repaired_no_469 (environment request) :
    ¬ PointerSubtractionAcrossChunks (subtractionModel repaired environment request) () := by
  apply sameChunkSizeSubtraction_excludes_469
  rintro left right ⟨outcome, actual⟩ _
  exact repaired_checked_event actual

end CWE.PointerExpressionProtocol
