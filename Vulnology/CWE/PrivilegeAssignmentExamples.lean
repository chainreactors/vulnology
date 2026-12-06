import Vulnology.CWE.AccessControl
import Vulnology.CWE.CWE266PrivilegeAssignment

namespace CWE.PrivilegeAssignmentExamples

structure Request where
  expected : List Nat
  before : List Nat
  deriving DecidableEq

def repaired (request : Request) : List Nat := request.expected

def excess (request : Request) : List Nat := 0 :: request.expected

def stripped (_ : Request) : List Nat := []

abbrev assignment (run : Request → List Nat) (request : Request) : PrivilegeAssignment Unit Nat Nat where
  management := {
    operation := .assign
    inScope := fun _ => True
    expected := fun _ right => right ∈ request.expected
    actual := fun _ right => right ∈ run request
    sphere := fun rights actor capability => rights actor capability }
  occurred := fun _ => True

theorem repaired_excludes_assignment (request) : ¬ IncorrectPrivilegeAssignment (assignment repaired request) () :=
  correctPrivilegeAssignment_excludes_defect rfl ()

theorem excess_assignment : IncorrectPrivilegeAssignment (assignment excess ⟨[], []⟩) () :=
  ⟨trivial, rfl, trivial, 0, fun same => (by decide : ¬ (0 : Nat) ∈ ([] : List Nat)) (same.mp (by decide))⟩

theorem lost_privilege_assignment : IncorrectPrivilegeAssignment (assignment stripped ⟨[7], [7]⟩) () :=
  ⟨trivial, rfl, trivial, 7, fun same => (by decide : ¬ (7 : Nat) ∈ ([] : List Nat)) (same.mpr (by decide))⟩

theorem no_assignment_no_266 (request) :
    ¬ IncorrectPrivilegeAssignment { assignment excess request with occurred := fun _ => False } () := fun h => h.1

theorem modification_not_assignment :
    ¬ IncorrectPrivilegeAssignment { assignment excess ⟨[], []⟩ with
      management := { (assignment excess ⟨[], []⟩).management with operation := .modify } } () := by
  rintro ⟨_, impossible, _⟩
  cases impossible

theorem duplicate_not_extra_control :
    ¬ IncorrectPrivilegeAssignment (assignment (fun request => request.expected ++ request.expected) ⟨[0], []⟩) () := by
  rintro ⟨_, _, _, capability, different⟩
  apply different
  simp [assignment]

theorem irrelevant_output_difference :
    ¬ IncorrectPrivilegeAssignment
      { assignment excess ⟨[], []⟩ with
        management := { (assignment excess ⟨[], []⟩).management with sphere := fun _ _ (_ : Nat) => False } } () := by
  rintro ⟨_, _, _, _, different⟩
  exact different Iff.rfl

end CWE.PrivilegeAssignmentExamples
