import Vulnology.CWE.PointerResultModel
import Vulnology.CWE.BufferPositionRange

/-! Return a logical allocation-relative pointer without reading memory. The
expected sub-buffer can be smaller than the enclosing allocation. An approved
end sentinel is explicit; one-past formation is distinct from a valid read. -/
namespace CWE.PointerResultProtocol

structure Pointer where
  allocation : Nat
  offset : Int
  deriving DecidableEq

structure Buffer where
  allocation : Nat
  start : Int
  extent : Nat
  allowEnd : Bool
  deriving DecidableEq

structure Environment where
  allocations : Nat → Option Nat
  expected : Buffer

structure Request where
  occurrence : Nat
  index : Option Int

inductive Program where
  | checked | uncheckedIndex | fixed (pointer : Pointer)
  | null | constant (value : Int) | rejectAll
  deriving DecidableEq

inductive Failure where
  | unknownEnvironment | invalidExpectedAllocation | invalidExpectedRange
  | missingIndex | invalidReturnAllocation | outsideAllocation | outsideExpectedBuffer | denied
  deriving DecidableEq

inductive Result where
  | pointer (value : Pointer)
  | null | number (value : Int) | error (reason : Failure)
  deriving DecidableEq

def Expected (buffer : Buffer) (pointer : Pointer) : Prop :=
  pointer.allocation = buffer.allocation ∧
    (BufferPositionRange.mk buffer.start buffer.extent buffer.allowEnd).Permitted pointer.offset

instance (buffer pointer) : Decidable (Expected buffer pointer) :=
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

def checkEnvironment (environment : Environment) : Except Failure Unit :=
  match environment.allocations environment.expected.allocation with
  | none => .error .invalidExpectedAllocation
  | some extent =>
    if 0 ≤ environment.expected.start ∧ environment.expected.start + environment.expected.extent ≤ extent then
      .ok ()
    else .error .invalidExpectedRange

/-- This symbolic interpreter allows one-past pointer formation. It does not
perform a read there or turn missing allocation metadata into a new object. -/
def returnPointer (environment : Environment) (pointer : Pointer) : Result :=
  match environment.allocations pointer.allocation with
  | none => .error .invalidReturnAllocation
  | some extent =>
    if 0 ≤ pointer.offset ∧ pointer.offset ≤ extent then .pointer pointer
    else .error .outsideAllocation

def checkedReturn (environment : Environment) (pointer : Pointer) : Result :=
  if Expected environment.expected pointer then returnPointer environment pointer
  else .error .outsideExpectedBuffer

def withEnvironment (available : Option Environment) (operation : Environment → Result) : Result :=
  match available with
  | none => .error .unknownEnvironment
  | some environment => match checkEnvironment environment with
    | .error reason => .error reason
    | .ok () => operation environment

def fromIndex (environment : Environment) (request : Request)
    (operation : Environment → Pointer → Result) : Result :=
  match request.index with
  | none => .error .missingIndex
  | some index => operation environment
      ⟨environment.expected.allocation, environment.expected.start + index⟩

/-- Programs which return NULL or a plain integer do not return a memory
pointer. Their values cannot be used as pointer-return execution evidence. -/
def run (program : Program) (available : Option Environment) (request : Request) : Result :=
  match program with
  | .null => .null
  | .constant value => .number value
  | .rejectAll => .error .denied
  | .checked => withEnvironment available (fun environment => fromIndex environment request checkedReturn)
  | .uncheckedIndex => withEnvironment available (fun environment => fromIndex environment request returnPointer)
  | .fixed pointer => withEnvironment available (fun environment => returnPointer environment pointer)

inductive AuditOutcome where
  | pointer | null | number | error (reason : Failure)
  deriving DecidableEq

structure Audit where
  occurrence : Nat
  outcome : AuditOutcome
  deriving DecidableEq

def outcome : Result → AuditOutcome
  | .pointer _ => .pointer
  | .null => .null
  | .number _ => .number
  | .error reason => .error reason

abbrev Operation := Option Environment → Request → Result

def execute (operation : Operation) (environment : Option Environment) (request : Request)
    (history : List Audit) : Result × List Audit :=
  let result := operation environment request
  (result, history ++ [⟨request.occurrence, outcome result⟩])

def model (program : Program) (environment : Environment) (request : Request) :
    PointerReturn Unit Pointer Buffer where
  inScope := fun _ => True
  expectedBuffer := fun _ => environment.expected
  returnsPointer := fun _ pointer => run program (some environment) request = .pointer pointer
  withinExpectedBuffer := Expected

theorem checkedReturn_expected {environment pointer returned}
    (actual : checkedReturn environment pointer = .pointer returned) : Expected environment.expected returned := by
  unfold checkedReturn at actual
  split at actual
  · rename_i expected
    unfold returnPointer at actual
    split at actual
    · cases actual
    · split at actual
      · cases actual
        exact expected
      · cases actual
  · cases actual

theorem checked_expected {environment request pointer}
    (actual : run .checked (some environment) request = .pointer pointer) :
    Expected environment.expected pointer := by
  unfold run withEnvironment at actual
  cases known : checkEnvironment environment with
  | error reason => simp [known] at actual
  | ok available =>
    cases available
    cases input : request.index with
    | none => simp [known, fromIndex, input] at actual
    | some index =>
      simp only [known, fromIndex, input] at actual
      exact checkedReturn_expected actual

theorem checked_no_466 (environment request) :
    ¬ PointerReturnOutsideExpectedRange (model .checked environment request) () :=
  expectedPointerReturns_exclude_466 (fun _ actual => checked_expected actual)

theorem checked_available (environment request index)
    (valid : checkEnvironment environment = .ok ()) (present : request.index = some index)
    (expected : Expected environment.expected
      ⟨environment.expected.allocation, environment.expected.start + index⟩) :
    run .checked (some environment) request = returnPointer environment
      ⟨environment.expected.allocation, environment.expected.start + index⟩ := by
  simp [run, withEnvironment, fromIndex, valid, present, checkedReturn, expected]

theorem checked_pointer_available (environment request index extent)
    (valid : checkEnvironment environment = .ok ()) (present : request.index = some index)
    (metadata : environment.allocations environment.expected.allocation = some extent)
    (lower : 0 ≤ environment.expected.start + index)
    (upper : environment.expected.start + index ≤ extent)
    (expected : Expected environment.expected
      ⟨environment.expected.allocation, environment.expected.start + index⟩) :
    run .checked (some environment) request = .pointer
      ⟨environment.expected.allocation, environment.expected.start + index⟩ := by
  rw [checked_available environment request index valid present expected]
  simp [returnPointer, metadata, lower, upper]

theorem execute_audit (operation environment request history) :
    (execute operation environment request history).2 = history ++
      [⟨request.occurrence, outcome (execute operation environment request history).1⟩] := rfl

end CWE.PointerResultProtocol
