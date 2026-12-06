import Vulnology.CWE.PointerAssignmentModel

/-! Real pointer-cell assignments, distinct from returning an address. The
reference obtains its value from an explicitly available host resolver. An
unavailable resolver never becomes zero or a built-in address. Fixed literal
syntax and dynamic resolution remain distinct even for equal numeric values. -/
namespace CWE.PointerAssignmentProtocol

abbrev Address := Nat
abbrev Cells := List (Nat × Address)

def write (cells : Cells) (slot : Nat) (address : Address) : Cells :=
  (slot, address) :: cells.filter (fun row => row.1 != slot)

theorem write_lookup (cells slot address) : List.lookup slot (write cells slot address) = some address := by
  simp [write, List.lookup]

structure Environment where
  resolved : Option Address

structure Request where
  occurrence : Nat
  slot : Nat

inductive Program where
  | resolve
  | literal (address : Address)
  | constant (address : Address)
  | rejectAll

inductive Failure where
  | unknownEnvironment | unresolvedAddress | inconsistentAssignmentResult | denied
  deriving DecidableEq

inductive Result where
  | assigned (address : Address)
  | returned (address : Address)
  | error (reason : Failure)
  deriving DecidableEq

inductive AuditOutcome where
  | assignedLiteral | assignedResolved | returned
  | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  slot : Nat
  outcome : AuditOutcome
  deriving DecidableEq

structure State where
  cells : Cells
  audit : List Audit
  deriving DecidableEq

/-- Assignment writes the same original slot. Existing duplicates of that
slot are replaced; unrelated cells are preserved. -/
def assign (state : State) (request : Request) (address : Address) : State × Result :=
  ({ state with cells := write state.cells request.slot address }, .assigned address)

def apply : Program → Option Environment → State → Request → State × Result
  | .literal address, _, state, request => assign state request address
  | .constant address, _, state, _ => (state, .returned address)
  | .rejectAll, _, state, _ => (state, .error .denied)
  | .resolve, none, state, _ => (state, .error .unknownEnvironment)
  | .resolve, some environment, state, request => match environment.resolved with
    | none => (state, .error .unresolvedAddress)
    | some address => assign state request address

/-- This tag describes the already selected operation. The model below does
not infer literal assignment or cell mutation from this audit tag. -/
def auditOutcome (program : Program) : Result → AuditOutcome
  | .returned _ => .returned
  | .error reason => .error reason
  | .assigned _ => match program with
    | .literal _ => .assignedLiteral
    | .resolve => .assignedResolved
    | .constant _ | .rejectAll => .error .inconsistentAssignmentResult

abbrev Operation := Option Environment → State → Request → State × Result

def execute (program : Program) (operation : Operation) (environment : Option Environment)
    (state : State) (request : Request) : State × Result :=
  let result := operation environment state request
  ({ result.1 with audit := result.1.audit ++
      [⟨request.occurrence, request.slot, auditOutcome program result.2⟩] }, result.2)

/-- Literal provenance comes from the closed source program, assignment from
its actual operation result AND authoritative cell update. Same-valued dynamic
resolution and constant return provide no literal assignment evidence. -/
def model (program : Program) (environment : Option Environment) (state : State) (request : Request) :
    PointerLiteralAssignment Unit Nat Address where
  inScope := fun _ => True
  assignsLiteral := fun _ slot address =>
    program = .literal address ∧ slot = request.slot ∧
      (apply program environment state request).2 = .assigned address ∧
      List.lookup slot (apply program environment state request).1.cells = some address
  isNull := fun address => address = 0

theorem resolve_no_587 (environment state request) :
    ¬ FixedNonNullPointerAssignment (model .resolve environment state request) () := by
  rintro ⟨_, _, _, ⟨impossible, _⟩, _⟩
  cases impossible

theorem literal_null_no_587 (environment state request) :
    ¬ FixedNonNullPointerAssignment (model (.literal 0) environment state request) () := by
  apply literalPointersAreNull_excludes_587
  rintro slot address ⟨same, _⟩
  exact (Program.literal.inj same).symm

theorem actual_nonnull_literal (environment state request address) (nonnull : address ≠ 0) :
    FixedNonNullPointerAssignment (model (.literal address) environment state request) () :=
  ⟨trivial, request.slot, address, ⟨rfl, rfl, rfl, write_lookup _ _ _⟩, nonnull⟩

theorem resolved_assignment_available (environment state request address)
    (known : environment.resolved = some address) :
    apply .resolve (some environment) state request = assign state request address := by
  simp [apply, known]

theorem apply_preserves_history (program environment state request) :
    (apply program environment state request).1.audit = state.audit := by
  cases program with
  | literal _ | constant _ | rejectAll => rfl
  | resolve => cases environment with
    | none => rfl
    | some environment => cases resolution : environment.resolved <;> simp [apply, resolution, assign]

theorem execute_audit (program environment state request) :
    (execute program (apply program) environment state request).1.audit = state.audit ++
      [⟨request.occurrence, request.slot,
        auditOutcome program (execute program (apply program) environment state request).2⟩] := by
  simp only [execute, apply_preserves_history]

end CWE.PointerAssignmentProtocol
